import re
from transformers.modeling_utils import PreTrainedModel
from patch import Inject
from std import computed

@Inject
class PreTrainedModel:
    def state_dict(self, *args, **kwargs):
        """Omit tied-weight duplicate keys (e.g. ``lm_head`` when it shares storage with ``embed``)."""
        state_dict = PreTrainedModel.state_dict.__func__(self, *args, **kwargs)
        if self.config.tie_word_embeddings and (_tied_weights_keys := self._tied_weights_keys):
            for k in _tied_weights_keys:
                state_dict.pop(k, None)
        return state_dict

    @computed
    def _checkpoint_key(self):
        if self._checkpoint_conversion_mapping:
            # copied from transformers/modeling_utils.py
            reverse_key_mapping = {v : re.sub(r"\(.*\)", "", k.lstrip("^")) for k, v in self._checkpoint_conversion_mapping.items()}
            def _checkpoint_key(key):
                for pattern, replacement in reverse_key_mapping.items():
                    key, n_replace = re.subn(pattern, replacement, key)
                    # Early exit of the loop
                    if n_replace:
                        break
                return key
            return _checkpoint_key
        return lambda key : key
