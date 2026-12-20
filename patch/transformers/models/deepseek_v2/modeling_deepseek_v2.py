import torch, math
from torch import nn
from transformers.models.gpt_oss.modeling_gpt_oss import apply_rotary_pos_emb
from transformers.modeling_rope_utils import _compute_yarn_parameters
from megatron.core import parallel_state, tensor_parallel
from megatron.core.transformer.attention import Attention, SelfAttention
from megatron.core.transformer.spec_utils import build_module
from patch import Inject, Extract
from std import computed
from ....attention import _flash_attention_forward


@Inject
class SelfAttention:

    @computed
    def get_mscale(cls):
        return Extract(_compute_yarn_parameters).get_mscale

    def apply_rotary_pos_emb(self, q, k, *rotary_pos_emb):
        b, h, s, d = q.shape
        q = q.view(b, h, s, d // 2, 2).transpose(4, 3).reshape(b, h, s, d)

        b, h, s, d = k.shape
        k = k.view(b, h, s, d // 2, 2).transpose(4, 3).reshape(b, h, s, d)
        return apply_rotary_pos_emb(q, k, *rotary_pos_emb)

    def __init__(self, config, submodules, **kwargs):
        Attention.__init__(
            self,
            config=config,
            submodules=submodules,
            attention_type="self",
            **kwargs
        )
        self.q_head_dim = config.qk_nope_head_dim + config.qk_rope_head_dim
        self.v_head_dim = config.kv_channels
        self.softmax_scale = self.q_head_dim ** -0.5 * self.get_mscale(40, 0.707) ** 2

        if config.q_lora_rank is None:
            world_size = parallel_state.get_tensor_model_parallel_world_size()
            self.q_proj = build_module(
                submodules.q_proj,
                config.hidden_size,
                config.num_attention_heads * self.q_head_dim,
                config=config,
                init_method=config.init_method,
                gather_output=False,
                bias=False,
                skip_bias_add=False,
                is_expert=False,
            )
        else:
            self.q_a_proj = build_module(
                submodules.q_a_proj,
                config.hidden_size,
                config.q_lora_rank,
                config=config,
                init_method=config.init_method,
                gather_output=False,
                bias=False,
                skip_bias_add=False,
                is_expert=False,
            )
            self.q_b_proj = build_module(
                submodules.q_b_proj,
                config.q_lora_rank // world_size,
                config.num_attention_heads * self.q_head_dim,
                config=config,
                init_method=config.init_method,
                gather_output=False,
                bias=False,
                skip_bias_add=False,
                is_expert=True,
            )

        self.kv_a_proj_with_mqa = build_module(
            submodules.kv_a_proj_with_mqa,
            config.hidden_size,
            config.kv_lora_rank + config.qk_rope_head_dim,
            config=config,
            init_method=config.init_method,
            gather_output=False,
            bias=False,
            skip_bias_add=False,
            is_expert=False,
        )

        self.kv_b_proj = build_module(
            submodules.kv_b_proj,
            config.kv_lora_rank,
            config.num_attention_heads * (self.q_head_dim - config.qk_rope_head_dim + self.v_head_dim),
            config=config,
            init_method=config.init_method,
            gather_output=False,
            bias=False,
            skip_bias_add=False,
            is_expert=True,
        )

        if config.q_lora_rank is not None:
            self.q_a_layernorm = build_module(
                submodules.q_a_layernorm,
                hidden_size=config.q_lora_rank // world_size,
                config=config,
                eps=config.layernorm_epsilon,
            )

        self.kv_a_layernorm = build_module(
            submodules.kv_a_layernorm,
            hidden_size=config.kv_lora_rank,
            config=config,
            eps=config.layernorm_epsilon,
        )

    def forward(self, 
        hidden_states, attention_mask,
        key_value_states=None,
        rotary_pos_emb=None,
        use_cache=False, past_key_value=None,
        packed_seq_params=None,
        **kwargs
    ):
        config = self.config
        # deepseek-v2
        if config.q_lora_rank is None:
            q, _ = self.q_proj(hidden_states)
        else:
            q, _ = self.q_a_proj(hidden_states)
            q, _ = self.q_b_proj(self.q_a_layernorm(q))
        q_len, bsz, _ = q.shape
        q = q.view(q_len, bsz, self.num_attention_heads_per_partition, self.q_head_dim)
        q_nope, q_pe = torch.split(
            q, [config.qk_nope_head_dim, config.qk_rope_head_dim], dim=-1
        )
        # hidden_states is of shape [q_len / tp, bsz, hidden_size]
        compressed_kv, _ = self.kv_a_proj_with_mqa(hidden_states)
        compressed_kv = tensor_parallel.gather_from_tensor_model_parallel_region(compressed_kv)  # https://github.com/alibaba/Pai-Megatron-Patch/issues/397
        compressed_kv, k_pe = torch.split(
            compressed_kv, [config.kv_lora_rank, config.qk_rope_head_dim], dim=-1
        )
        k_pe = k_pe.transpose(0, 1)
        k_pe = k_pe.view(bsz, q_len, 1, config.qk_rope_head_dim).transpose(1, 2)

        kv, _ = self.kv_b_proj(self.kv_a_layernorm(compressed_kv))
        kv = kv.view(q_len, bsz, self.num_attention_heads_per_partition, config.qk_nope_head_dim + self.v_head_dim)

        k_nope, value_states = torch.split(
            kv, [config.qk_nope_head_dim, self.v_head_dim], dim=-1
        )
        kv_seq_len = k_nope.shape[0]
        if past_key_value:
            kv_seq_len += past_key_value[0].shape[2]
        q_pe = q_pe.permute(1, 2, 0, 3)
        q_pe, k_pe = self.apply_rotary_pos_emb(q_pe, k_pe, *rotary_pos_emb)

        query_states = q_pe.new_empty(bsz, self.num_attention_heads_per_partition, q_len, self.q_head_dim)

        q_nope = q_nope.permute(1, 2, 0, 3)
        query_states[..., :config.qk_nope_head_dim] = q_nope
        query_states[..., config.qk_nope_head_dim:] = q_pe

        key_states = k_pe.new_empty(bsz, self.num_attention_heads_per_partition, q_len, self.q_head_dim)

        k_nope = k_nope.permute(1, 2, 0, 3)
        key_states[..., :config.qk_nope_head_dim] = k_nope
        key_states[..., config.qk_nope_head_dim :] = k_pe
        if self.use_flash_attn:
            if self.q_head_dim != self.v_head_dim:
                value_states = nn.functional.pad(value_states, [0, self.q_head_dim - self.v_head_dim])

        if past_key_value is not None:
            # reuse k, v, self_attention
            key_states = torch.cat([past_key_value[0], key_states], dim=-2)
            # value_states.shape = [seq_len, batch_size, num_heads, head_dim]
            value_states = torch.cat([past_key_value[1], value_states], dim=0)
        if use_cache:
            # key_states.shape = [batch_size, num_heads, seq_len, head_dim]
            # value_states.shape = [seq_len, batch_size, num_heads, head_dim]
            past_key_value = key_states, value_states

        if self.use_flash_attn:
            # TODO: These transpose are quite inefficient but Flash Attention requires the layout [batch_size, sequence_length, num_heads, head_dim].
            # We would need to refactor the KV cache to be able to avoid many of these transpose/reshape/view.
            query_states = query_states.transpose(1, 2)
            key_states = key_states.transpose(1, 2)
            value_states = value_states.transpose(0, 1)

            dropout_rate = config.attention_dropout if self.training else 0.0
            attn_output = _flash_attention_forward(
                query_states,
                key_states,
                value_states,
                attention_mask,
                q_len,
                dropout=dropout_rate,
                softmax_scale=self.softmax_scale,
            )
            if self.q_head_dim != self.v_head_dim:
                attn_output = attn_output[..., :self.v_head_dim]

            attn_output = attn_output.transpose(0, 1)
        else:
            value_states = value_states.permute(1, 2, 0, 3)
            attn_weights = (
                torch.matmul(query_states, key_states.transpose(2, 3)) * self.softmax_scale
            )

            if attention_mask is not None:
                attention_mask = attention_mask.to(torch.bfloat16)
                attention_mask[attention_mask > 0] = -3.3895e+38
                attn_weights = attn_weights + attention_mask

            # upcast attention to fp32
            attn_weights = nn.functional.softmax(
                attn_weights, dim=-1, dtype=torch.float32
            ).to(query_states.dtype)
            attn_weights = nn.functional.dropout(
                attn_weights, p=config.attention_dropout, training=self.training
            )
            attn_output = torch.matmul(attn_weights, value_states)

            attn_output = attn_output.permute(2, 0, 1, 3)

        core_attn_out = attn_output.reshape(q_len, bsz, self.num_attention_heads_per_partition * self.v_head_dim)

        output, bias = self.linear_proj(core_attn_out)
        return output, bias, past_key_value
