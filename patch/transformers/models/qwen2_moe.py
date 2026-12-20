'''
Steps to deploy the qwen2-moe codes in Keras-RLHF bases on Megatron-LM and Pai-Megatron-Patch: 

1. compare folders of:
Megatron-LM/megatron/core
Pai-Megatron-Patch/megatron_patch/model/qwen2

2. compare folders of:
Megatron-LM/megatron/core/transformer
Pai-Megatron-Patch/megatron_patch/model/qwen2

3. compare files of:
Megatron-LM/megatron/core/models/gpt/gpt_layer_specs.py
Pai-Megatron-Patch/megatron_patch/model/qwen2/layer_specs.py

4. compare files of:
Megatron-LM/megatron/core/models/gpt/gpt_model.py
Pai-Megatron-Patch/megatron_patch/model/qwen2/model.py
'''

from transformers.models.qwen2_moe.modeling_qwen2_moe import Qwen2MoeForCausalLM, Qwen2MoeForSequenceClassification
from .auto import set_common_interface


set_common_interface(Qwen2MoeForCausalLM, Qwen2MoeForSequenceClassification)
