import torch
from torch import distributed
from megatron.core.transformer.mlp import MLP
from megatron.core.transformer.moe.token_dispatcher import MoEAllGatherTokenDispatcher
from megatron.core.tensor_parallel import reduce_scatter_to_sequence_parallel_region
from ....megatron.core.parallel_state import ParallelState
from patch import Inject


# this corresponds to MLP implementation inside GptOssExperts
@Inject
class MLP:
    alpha = 1.702
    @property
    def limit(self):
        return self.config.swiglu_limit

    def forward(self, hidden_states, per_token_scale=None):
        """Perform the forward pass through the MLP block."""
        # [s, b, 4 * h/p]
        # gate_up_proj[expert_idx, :, :hidden_dim // tp].T corresponds to self.linear_fc1.weight
        # gate_up_proj_bias[expert_idx, :hidden_dim // tp] corresponds to self.linear_fc1.bias
        intermediate_parallel, bias_parallel = self.linear_fc1(hidden_states)

        gate_up = intermediate_parallel + bias_parallel
        gate, up = gate_up.chunk(2, -1)  # differ from transformers/models/gpt_oss/modeling_gpt_oss.py
        gate = gate.clamp(min=None, max=self.limit)
        up = up.clamp(min=-self.limit, max=self.limit)
        glu = gate * torch.sigmoid(gate * self.alpha)
        gated_output = (up + 1) * glu

        # down_proj[expert_idx, :hidden_dim // tp].T corresponds to self.linear_fc2.weight
        # down_proj_bias[expert_idx] corresponds to self.linear_fc2.bias
        output, output_bias = self.linear_fc2(gated_output)
        per_token_scale = per_token_scale.unsqueeze(-1)
        return output * per_token_scale, output_bias * per_token_scale


@Inject
class MoEAllGatherTokenDispatcher:
    def token_unpermutation(self, hidden_states, bias=None):
        hidden_states, _ = MoEAllGatherTokenDispatcher.token_unpermutation.__func__(self, hidden_states)
        bias = self.sharded_token_unpermutation(
            bias, 
            *hidden_states.shape[:2],
            global_indices=self.reversed_local_input_permutation_mapping,
        )
        return hidden_states + bias, None

    def sharded_token_unpermutation(self, bias, seq_length_per_tp, batch_size, global_indices):
        tp = ParallelState.tensor_model_parallel.world_size
        ep = ParallelState.expert_model_parallel.world_size
        seq_length = seq_length_per_tp * tp
        num_tokens = seq_length * batch_size
        max_length = ep * num_tokens
        sum_num_tokens = len(bias)
        if ep > 1:
            sum_num_tokens = torch.tensor(sum_num_tokens, dtype=torch.int, device='cuda')
            distributed.all_reduce(sum_num_tokens, group=ParallelState.expert_model_parallel.group)
        assert sum_num_tokens == max_length * self.config.moe_router_topk
        hidden_size = self.config.hidden_size
        assert self.hidden_shape_before_permute == (max_length, hidden_size)
        sharded_num_tokens = num_tokens // tp
        batch_index = global_indices // seq_length
        local_indices = global_indices % seq_length
        # assert global_indices.max() < max_length, global_indices might be empty?

        # Compute local sequence range for this shard
        rank = ParallelState.tensor_model_parallel.rank
        seq_start_index = rank * seq_length_per_tp
        seq_end_index = seq_start_index + seq_length_per_tp

        # Mask global_indices to only include tokens in this shard
        shard_mask = (local_indices >= seq_start_index) & (local_indices < seq_end_index)

        # Convert global indices to local shard indices
        shard_local_indices = local_indices[shard_mask] - seq_start_index
        shard_indices = shard_local_indices + batch_index[shard_mask] * seq_length_per_tp

        # Create an output tensor filled with zeros
        output = torch.zeros(
            (sharded_num_tokens * ep, hidden_size), 
            dtype=bias.dtype,
            device=bias.device
        )
        '''python
        # for debugging
        start_indices = (torch.concat([torch.tensor([max_length]).cuda(), global_indices[:-1]], 0) > global_indices).nonzero()
        end_indices = torch.concat([start_indices[1:], torch.tensor([[max_length]]).cuda()], 0)
        slices = torch.concat([start_indices, end_indices], 1)
        assert slices.shape == (self.config.num_moe_experts // ep, 2)
        global_pieces = [global_indices[slice(*slices)] for slices in slices]
'''
        # Scatter add only for this shard
        # output.scatter_add_(0, shard_indices.unsqueeze(1).expand(-1, hidden_size), bias[shard_mask])
        output.index_add_(0, shard_indices, bias[shard_mask])
        '''python
        # equivalent python code:
        bias = bias[shard_mask]
        for i in range(bias.shape[0]):
            output[shard_indices[i]] += bias[i]
        '''
        if ep > 1:
            # group = get_expert_model_parallel_group() # need revision!
            output = reduce_scatter_to_sequence_parallel_region(output, ParallelState.expert_model_parallel.group)
        assert self.hidden_shape == (seq_length_per_tp, batch_size, hidden_size)
        return output.view(self.hidden_shape)
