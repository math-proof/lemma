import os, shutil
from transformers import AutoConfig
from patch.core import CausalLM
from std import batches
from std.debug import compare as debug_compare

def reduce_model(self):
    self.history = [None]
    args = self.args
    args.save_model_steps = args.patience = 0
    if index_json := self.index_json:
        state_dict = self.model.state_dict()
        state_dict_keys = {self.model._checkpoint_key(key) for key in state_dict}
        for key in index_json['weight_map'].keys() - state_dict_keys:
            del index_json['weight_map'][key]

        [*model_file] = {*index_json['weight_map'].values()}
        # assert len(model_file) == len(self.model_file)
        [*dequantized_keys] = state_dict_keys - index_json['weight_map'].keys()
        if dequantized_keys:
            model_file.sort()
            dequantized_keys.sort()
            [*buckets] = batches(dequantized_keys, len(dequantized_keys) / len(model_file))
            assert len(buckets) == len(model_file)
            for keys, model_file in zip(buckets, model_file):
                for key in keys:
                    index_json['weight_map'][key] = model_file
        assert len(state_dict.keys()) == len(index_json['weight_map'].keys())
        self.save_weights_index_file()
    self.save_weights()
    new_path = os.path.dirname(self.pretrained_model) + '/' + self.task
    shutil.move(self.model_path, new_path)
    return self.pretrained_model, new_path


def compare(old_path, new_path, torch_dtype=None, ref_compare=False, **config):
    if not old_path.startswith('/'):
        old_path = CausalLM.assets + old_path
    if torch_dtype is None:
        model_config = AutoConfig.from_pretrained(old_path)
        torch_dtype = model_config.torch_dtype
        if not torch_dtype:
            torch_dtype = model_config.to_dict()['torch_dtype']
    if not new_path.startswith('/'):
        new_path = CausalLM.assets + new_path
    new_model = CausalLM(
        new_path,
        '',
        False,
        device='cpu',
        torch_dtype=torch_dtype
    )

    old_model = CausalLM(
        old_path,
        '',
        False,
        device='cpu',
        torch_dtype=torch_dtype,
        config={
            'num_hidden_layers': new_model.model.config.num_hidden_layers,
            **config
        }
    )

    old_weights = old_model.model.state_dict()
    new_weights = new_model.model.state_dict()
    print(f'compare {old_path} with {new_path}')
    for key in debug_compare(old_weights, new_weights):
        bool = old_weights[key] == new_weights[key]
        print("match percent at {key}:", bool.sum() / bool.numel())

    if ref_compare:
        ref_model = CausalLM(
            old_path,
            '',
            False,
            device='cpu',
            torch_dtype=torch_dtype,
        )
        ref_weights = ref_model.model.state_dict()
        print(f'compare {old_path} with {old_path}(ref)')
        for key in debug_compare(old_weights, ref_weights):
            bool = old_weights[key] == ref_weights[key]
            print("match percent at {key}:", bool.sum() / bool.numel())


def shrink_model(old_model, new_model, num_hidden_layers, torch_dtype=None, **config):
    *old_path, old_model_name = old_model.split('/')
    *new_path, new_model_name = new_model.split('/')
    assert old_path == new_path
    compare(*reduce_model(
        CausalLM(
            CausalLM.assets + old_model,
            new_model_name,
            True,
            device='cpu',
            torch_dtype=torch_dtype,
            config={
                'num_hidden_layers': num_hidden_layers,
                **config
            }
        )),
        torch_dtype=torch_dtype,
        **config
    )


if __name__ == '__main__':
    old_model = 'google/gemma-3-12b-it'
    new_model = 'google/gemma-3-3b'
    config = {
        "layer_types": [
            *["sliding_attention"] * 5,
            "full_attention"
        ] * 2,
        # 'torch_dtype': 'auto' # for gpt-oss
    }
    shrink_model(old_model, new_model, 12, **config)

