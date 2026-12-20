from transformers.models.deepseek_v2.configuration_deepseek_v2 import DeepseekV2Config
from patch import Inject

@Inject
class DeepseekV2Config:
    @property
    def kv_channels(self):
        # different from `getattr(self, 'head_dim', None) or self.hidden_size // self.num_attention_heads`, since head_dim is defined as qk_rope_head_dim
        return self.hidden_size // self.num_attention_heads