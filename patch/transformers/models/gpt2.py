from patch import Inject
from transformers.models.gpt2.modeling_gpt2 import GPT2PreTrainedModel, GPT2LMHeadModel, GPT2ForSequenceClassification, GPT2Config
from transformers.modeling_utils import ALL_ATTENTION_FUNCTIONS
from .auto import set_common_interface


set_common_interface(GPT2LMHeadModel, GPT2ForSequenceClassification)


@Inject
class GPT2PreTrainedModel:
    @property
    def model(self):
        return self.transformer


@Inject
class GPT2Config:
    @property
    def _attn_implementation(self):
        return self.__dict__.get('_attn_implementation', 'eager')

    @_attn_implementation.setter
    def _attn_implementation(self, attn_implementation):
        if attn_implementation in ALL_ATTENTION_FUNCTIONS:
            self.__dict__['_attn_implementation'] = attn_implementation

