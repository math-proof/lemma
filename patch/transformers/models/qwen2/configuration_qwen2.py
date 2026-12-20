from patch import Inject
from transformers.models.qwen2.configuration_qwen2 import Qwen2Config


@Inject
class Qwen2Config:
    # Qwen2Attention in modeling_qwen2 uses Q/K/V Linear(bias=True); many hub `config.json`
    # files omit a flag, so we declare this for `getattr(config, "attention_bias", ...)` in Megatron.
    # Unannotated assignment: metaprogram `class_injection` must `setattr` on the real class.
    attention_bias = True
