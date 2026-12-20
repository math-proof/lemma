'''
Steps to deploy the qwen3-moe codes in Keras-RLHF bases on Megatron-LM and Pai-Megatron-Patch: 

1. compare folders of:
Megatron-LM/megatron/core
Pai-Megatron-Patch/megatron_patch/model/qwen3

2. compare folders of:
Megatron-LM/megatron/core/transformer
Pai-Megatron-Patch/megatron_patch/model/qwen3

3. compare files of:
Megatron-LM/megatron/core/models/gpt/gpt_layer_specs.py
Pai-Megatron-Patch/megatron_patch/model/qwen3/layer_specs.py

4. compare files of:
Megatron-LM/megatron/core/models/gpt/gpt_model.py
Pai-Megatron-Patch/megatron_patch/model/qwen3/model.py
'''

from transformers.models.qwen3_moe.modeling_qwen3_moe import Qwen3MoeForCausalLM, Qwen3MoeForSequenceClassification
from .auto import set_common_interface


set_common_interface(Qwen3MoeForCausalLM, Qwen3MoeForSequenceClassification)
