from transformers.models.qwen2.modeling_qwen2 import Qwen2ForCausalLM, Qwen2ForSequenceClassification
from ..auto import set_common_interface


set_common_interface(Qwen2ForCausalLM, Qwen2ForSequenceClassification)
