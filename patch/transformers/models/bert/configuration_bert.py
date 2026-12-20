from patch import Inject
from transformers.models.bert.configuration_bert import BertConfig
from transformers.modeling_utils import ALL_ATTENTION_FUNCTIONS


@Inject
class BertConfig:
    @property
    def _attn_implementation(self):
        return self.__dict__.get('_attn_implementation', 'eager')

    @_attn_implementation.setter
    def _attn_implementation(self, attn_implementation):
        if attn_implementation in ALL_ATTENTION_FUNCTIONS:
            self.__dict__['_attn_implementation'] = attn_implementation

