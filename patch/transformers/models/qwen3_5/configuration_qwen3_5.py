from patch import Inject
from transformers.models.qwen3_5.configuration_qwen3_5 import Qwen3_5Config


@Inject
class Qwen3_5Config:
    @property
    def vocab_size(self):
        return self.text_config.vocab_size

    @property
    def max_position_embeddings(self):
        return self.text_config.max_position_embeddings

    @property
    def num_hidden_layers(self):
        return self.text_config.num_hidden_layers

    @num_hidden_layers.setter
    def num_hidden_layers(self, num_hidden_layers):
        self.text_config.num_hidden_layers = num_hidden_layers

    @property
    def layer_types(self):
        return self.text_config.layer_types

    @layer_types.setter
    def layer_types(self, layer_types):
        self.text_config.layer_types = layer_types
