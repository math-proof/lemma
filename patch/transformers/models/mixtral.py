'''
Steps to deploy the mixtral codes in Keras-RLHF bases on Megatron-LM and Pai-Megatron-Patch: 

1. compare folders of:
Megatron-LM/megatron/core
Pai-Megatron-Patch/megatron_patch/model/mixtral

2. compare folders of:
Megatron-LM/megatron/core/transformer
Pai-Megatron-Patch/megatron_patch/model/mixtral

3. compare files of:
Megatron-LM/megatron/core/models/gpt/gpt_layer_specs.py
Pai-Megatron-Patch/megatron_patch/model/mixtral/layer_specs.py

4. compare files of:
Megatron-LM/megatron/core/models/gpt/gpt_model.py
Pai-Megatron-Patch/megatron_patch/model/mixtral/model.py
'''

from transformers.models.mixtral.modeling_mixtral import MixtralForCausalLM, MixtralForSequenceClassification
from .auto import set_common_interface


set_common_interface(MixtralForCausalLM, MixtralForSequenceClassification)
