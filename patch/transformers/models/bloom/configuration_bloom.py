import torch
from transformers.models.bloom.configuration_bloom import BloomConfig
from patch import Inject


@Inject
class BloomConfig:
    @property
    def intermediate_size(self):
        return self.hidden_size * 4

    @property
    def max_position_embeddings(self):
        return 1024

    @property
    def hidden_act(self):
        ...

    @property
    def _attn_implementation(self):
        return self.__dict__.get('_attn_implementation', 'eager')

    @_attn_implementation.setter
    def _attn_implementation(self, attn_implementation):
        if attn_implementation:
            self.__dict__['_attn_implementation'] = attn_implementation

    @property
    def torch_dtype(self):
        return self.__dict__.get('torch_dtype', torch.float16)

    @torch_dtype.setter
    def torch_dtype(self, torch_dtype):
        if torch_dtype:
            self.__dict__['torch_dtype'] = torch_dtype


__all__ = ()
