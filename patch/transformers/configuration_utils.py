import logging
from transformers.configuration_utils import PretrainedConfig
from patch import Inject

logging.getLogger("transformers.generation.configuration_utils").setLevel(logging.ERROR)

@Inject
class PretrainedConfig:
    @property
    def kv_channels(self):
        # code from transformers/models/qwen3/modeling_qwen3.py#Qwen3Attention
        # the same rule applies to llama, bloom, mistral, mixtral, qwen2, qwen2-moe, qwen3, qwen3-moe, gpt_oss, but not deepseek_v2
        return getattr(self, 'head_dim', None) or self.hidden_size // self.num_attention_heads