import os
from torch import nn
from contextlib import nullcontext
from patch import __set__, Inject
from transformers.models.auto.modeling_auto import AutoModelForSequenceClassification, AutoModelForCausalLM
from transformers.models.auto.auto_factory import _BaseAutoModelClass


from_pretrained__func__ = _BaseAutoModelClass.from_pretrained.__func__
_BaseAutoModelClass.from_pretrained_hf = classmethod(from_pretrained__func__)


class PackageMethodInjection:

    def __new__(cls, config=None, ignore_mismatched_sizes=None, **_):
        if config and ignore_mismatched_sizes:
            # del sys.modules.pop('transformers.modeling_utils')
            self = super().__new__(cls)
            self.num_labels = config.num_labels
            return self
        return nullcontext()

    def __enter__(self):
        from transformers import modeling_utils
        self.modeling_utils = modeling_utils

        self.get_checkpoint_shard_files = modeling_utils.get_checkpoint_shard_files
        @__set__(modeling_utils)
        def get_checkpoint_shard_files(*args, **kwargs):
            shard_filenames, sharded_metadata = self.get_checkpoint_shard_files(*args, **kwargs)
            if 'lm_head.weight' in sharded_metadata['weight_map']:
                if 'score.weight' not in sharded_metadata['weight_map']:
                    sharded_metadata['weight_map']['score.weight'] = sharded_metadata['weight_map']['lm_head.weight']
                if 'score.weight' not in sharded_metadata['all_checkpoint_keys']:
                    sharded_metadata['all_checkpoint_keys'].append('score.weight')
            return shard_filenames, sharded_metadata

        self.load_state_dict = modeling_utils.load_state_dict
        @__set__(modeling_utils)
        def load_state_dict(*args, **kwargs):
            state_dict = self.load_state_dict(*args, **kwargs)
            if 'lm_head.weight' in state_dict:
                score_weight = state_dict.pop('lm_head.weight')
                score_weight = score_weight[:self.num_labels]
                state_dict['score.weight'] = score_weight
            return state_dict

        return self

    def __exit__(self, *_):
        self.modeling_utils.load_state_dict = self.load_state_dict
        self.modeling_utils.get_checkpoint_shard_files = self.get_checkpoint_shard_files


@Inject
class AutoModelForSequenceClassification:
    @classmethod
    def from_pretrained_hf(cls, pretrained_model_name_or_path, *model_args, **kwargs):
        with PackageMethodInjection(**kwargs):
            return from_pretrained__func__(cls, pretrained_model_name_or_path, *model_args, **kwargs)

@__set__(AutoModelForCausalLM, AutoModelForSequenceClassification)
@classmethod
def from_pretrained(cls, pretrained_model_name_or_path, *model_args, **kwargs):
    # huggingface model needn't `args` to load a checkpoint `from_pretrained`
    from_pretrained = (cls.from_pretrained_vllm if kwargs['args'].gpu_memory_utilization else cls.from_pretrained_te) if 'args' in kwargs else cls.from_pretrained_hf
    return from_pretrained(pretrained_model_name_or_path, *model_args, **kwargs)

class AutoModelForCausalLMWithValueHead(AutoModelForCausalLM):

    @classmethod
    def from_pretrained_hf(cls, *args, **kwargs):
        model = AutoModelForCausalLM.from_pretrained_hf(*args, **kwargs)
        # create a critic/value network on top of the model
        config = model.config
        hidden_size = config.hidden_size
        model.score = nn.Linear(
            hidden_size,
            1,
            device=model.device,
            dtype=config.torch_dtype
        )

        @__set__(model)
        def state_dict(self, *args, destination=None, prefix='', keep_vars=False):
            state_dict = nn.Module.state_dict(self, *args, destination=destination, prefix=prefix, keep_vars=keep_vars)
            if 'score.weight' in state_dict:
                del state_dict['score.weight']
                if 'score.bias' in state_dict:
                    del state_dict['score.bias']
            return state_dict

        return model
