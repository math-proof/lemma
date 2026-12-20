from models import *
import torch, json
from typing import Dict, List
from transformers import AutoModelForSequenceClassification, AutoTokenizer
from patch.core import SequenceClassification


pretrained_model_name_or_path = SequenceClassification.assets + "RLHFlow/ArmoRM-Llama3-8B-v0.1"


def test():
    device = "cuda:0"
    path = pretrained_model_name_or_path
    model = AutoModelForSequenceClassification.from_pretrained(
        path, 
        device_map=device, 
        trust_remote_code=True, 
        torch_dtype=torch.bfloat16
    )
    tokenizer = AutoTokenizer.from_pretrained(path, use_fast=True)
    # We load a random sample from the validation set of the HelpSteer dataset
    prompt = 'What are some synonyms for the word "beautiful"?'
    response = "Nicely, Beautifully, Handsome, Stunning, Wonderful, Gorgeous, Pretty, Stunning, Elegant"
    messages = [
        {
            "role": "user", 
            "content": prompt
        },
        {
            "role": "assistant", 
            "content": response
        }
    ]
    input_ids = tokenizer.apply_chat_template(messages, return_tensors="pt").to(device)
    with torch.no_grad():
        output = model(input_ids)
        # Multi-objective rewards for the response
        multi_obj_rewards = output.rewards.cpu().float() 
        # The gating layer's output is conditioned on the prompt
        gating_output = output.gating_output.cpu().float()
        # The preference score for the response, aggregated from the 
        # multi-objective rewards with the gating layer
        preference_score = output.score.cpu().float()  
    # We apply a transformation matrix to the multi-objective rewards
    # before multiplying with the gating layer's output. This mainly aims
    # at reducing the verbosity bias of the original reward objectives
    obj_transform = model.reward_transform_matrix.data.cpu().float()
    # The final coefficients assigned to each reward objective
    multi_obj_coeffs = gating_output @ obj_transform.T
    # The preference score is the linear combination of the multi-objective rewards with
    # the multi-objective coefficients, which can be verified by the following assertion
    assert torch.isclose(torch.sum(multi_obj_rewards * multi_obj_coeffs, dim=1), preference_score, atol=1e-3) 
    # Find the top-K reward objectives with coefficients of the highest magnitude
    K = 3
    top_obj_dims = torch.argsort(torch.abs(multi_obj_coeffs), dim=1, descending=True,)[:, :K]
    top_obj_coeffs = torch.gather(multi_obj_coeffs, dim=1, index=top_obj_dims)

    # The attributes of the 19 reward objectives
    attributes = [
        'helpsteer-helpfulness',
        'helpsteer-correctness',
        'helpsteer-coherence',
        'helpsteer-complexity',
        'helpsteer-verbosity',
        'ultrafeedback-overall_score',
        'ultrafeedback-instruction_following',
        'ultrafeedback-truthfulness',
        'ultrafeedback-honesty',
        'ultrafeedback-helpfulness',
        'beavertails-is_safe',
        'prometheus-score',
        'argilla-overall_quality',
        'argilla-judge_lm',
        'code-complexity',
        'code-style',
        'code-explanation',
        'code-instruction-following',
        'code-readability'
    ]

    example_index = 0
    for i in range(K):
        attribute = attributes[top_obj_dims[example_index, i].item()]
        coeff = top_obj_coeffs[example_index, i].item()
        print(f"{attribute}: {round(coeff,5)}")
    # code-complexity: 0.19922
    # helpsteer-verbosity: -0.10864
    # ultrafeedback-instruction_following: 0.07861

    # The actual rewards of this example from the HelpSteer dataset
    # are [3,3,4,2,2] for the five helpsteer objectives: 
    # helpfulness, correctness, coherence, complexity, verbosity
    # We can linearly transform our predicted rewards to the 
    # original reward space to compare with the ground truth
    helpsteer_rewards_pred = multi_obj_rewards[0, :5] * 5 - 0.5
    print(helpsteer_rewards_pred)
    # [2.78125   2.859375  3.484375  1.3847656 1.296875 ]


class ArmoRMPipeline:
    def __init__(self, model_id, device_map="cuda:0", torch_dtype=torch.bfloat16, trust_remote_code=False):
        from transformers.utils import is_flash_attn_2_available
        self.model = AutoModelForSequenceClassification.from_pretrained(
            model_id,
            device_map=device_map,
            trust_remote_code=trust_remote_code,
            torch_dtype=torch_dtype,
            attn_implementation='flash_attention_2' if is_flash_attn_2_available() else 'eager',
        )
        self.tokenizer = AutoTokenizer.from_pretrained(
            model_id,
            use_fast=True,
        )
        self.device = self.model.device
        self.tokenizer.model_max_length = self.model.config.max_position_embeddings
        del AutoModelForSequenceClassification._model_mapping._extra_content[type(self.model.config)]

    def __call__(self, messages: List[Dict[str, str]]) -> Dict[str, float]:
        """
        messages: OpenAI chat messages to be scored
        Note: no batching since due to length differences, the model will have to pad to the max length which is not efficient
        Returns: a dictionary with the score between 0 and 1
        """
        input_ids = self.tokenizer.apply_chat_template(
            messages,
            return_tensors="pt",
            padding=True,
            truncation=True,
        ).to(self.device)
        with torch.no_grad():
            output = self.model(input_ids)
            score = output.score.float().item()
        return {"score": score}


# Create Reward Model Pipeline 
rm = ArmoRMPipeline(pretrained_model_name_or_path, trust_remote_code=True)

from models.gpt.chat.reward import instance, render
from models.gpt.chat.sft import convert_prompt

def score(prompt, answer, context=None):
    return rm(render(prompt, answer, context))['score']


def test_instance(data):
    data = convert_prompt(data.copy(), data['lang'])
    prompt = data['text']
    answer = json.loads(data['answer'])
    context = data['context']
    return score(prompt, answer[0], context=context), score(prompt, answer[1], context=context)


def copy(lhs, rhs):
    lhs.copy_(rhs)
    assert (lhs.cpu() == rhs.cpu()).all()

new_model = 'RLHFlow/Llama3-8B-v0.6/reward'
def save_weight():
    # suppose new_model is copied from ArmoRM-Llama3-8B-v0.1, we want to make new_model megatron trainable
    self = instance(
        new_model, 
        ignore_mismatched_sizes=True, 
        device='cuda:1', 
        config={
            'num_labels' : 32, 
            'torch_dtype' : 'bfloat16', 
            'vocab_size' : 128256,  # original vocab_size = 128257
            'pad_token_id' : 128255,  # original pad_token_id = 128256
            "gating": {
                "bias": 7,
                "hidden_dim": 1024,
                "num_layers": 4,
                "temperature": 10
            },
        }
    )
    extra_size = self.model.config.num_labels - rm.model.config.num_objectives

    copy(
        self.model.model.embed_tokens.weight.data,
        rm.model.model.embed_tokens.weight.data[:self.model.config.vocab_size]
    )

    regression_layer = rm.model.regression_layer.weight.data
    copy(
        self.model.score.regression_layer.weight.data,
        torch.vstack([
            regression_layer,
            torch.zeros(
                extra_size,
                regression_layer.shape[1],
                dtype=regression_layer.dtype,
                device=regression_layer.device
            )
        ])
    )

    reward_transform_matrix = rm.model.reward_transform_matrix.data.T
    reward_transform_matrix = torch.vstack([
        reward_transform_matrix,
        torch.zeros(
            extra_size,
            reward_transform_matrix.shape[1],
            dtype=reward_transform_matrix.dtype,
            device=reward_transform_matrix.device
        )
    ])
    copy(
        self.model.score.reward_transform_matrix.weight.data,
        torch.hstack([
            reward_transform_matrix,
            torch.vstack([
                torch.zeros(
                    reward_transform_matrix.shape[0] - extra_size,
                    extra_size,
                    dtype=reward_transform_matrix.dtype,
                    device=reward_transform_matrix.device
                ),
                torch.eye(extra_size).to(reward_transform_matrix.dtype).to(reward_transform_matrix.device)
            ])
        ])
    )

    index_json = self.index_json
    weight_map = index_json['weight_map']

    for i, (source, target) in enumerate(zip(rm.model.gating.layers, self.model.score.gating.layers)):
        has_bias = target.bias is not None
        if not has_bias:
            weight_map.pop(f'score.gating.layers.{i}.bias', None)

        if i < len(self.model.score.gating.layers) - 1:
            copy(target.weight.data, source.weight.data)
            if has_bias:
                copy(target.bias.data, source.bias.data)
        else:
            weight = source.weight.data
            copy(
                target.weight.data,
                torch.vstack([
                    weight,
                    torch.zeros(
                        extra_size,
                        weight.shape[1],
                        dtype=weight.dtype,
                        device=weight.device
                    )
                ])
            )
            if has_bias:
                bias = source.bias.data
                copy(
                    target.bias.data,
                    torch.hstack([
                        bias,
                        -torch.ones(
                            extra_size,
                            dtype=bias.dtype,
                            device=bias.device
                        ) * torch.inf
                    ])
                )

    for i in range(len(self.model.score.gating.layers)):
        weight_map.pop(f'gating.layers.{i}.bias', None)
        weight_map.pop(f'gating.layers.{i}.weight', None)
    weight_map.pop('logit_scale', None)
    weight_map.pop('score.gating.logit_scale', None)
    weight_map.pop('score.reward_transform_matrix', None)
    weight_map.pop('reward_transform_matrix', None)
    weight_map.pop('regression_layer.weight', None)

    self.save_config()
    self.save_weights_index_file()
    self.args.patience = 0
    self.history = [None]
    self.save_weights()
    tokenizer_config_path = self.model_path + 'tokenizer_config.json'
    with open(tokenizer_config_path) as fp:
        tokenizer_config = json.load(fp)
    with open(tokenizer_config_path, 'w') as fp:
        tokenizer_config["pad_token"] = self.tokenizer.decode([128255])
        json.dump(tokenizer_config, fp, indent=2, sort_keys=True)

def test_instance_with_reward(data):
    reward_model = instance(new_model, device='cuda:1')
    data = convert_prompt(data.copy(), data['lang'])
    prompt = data['text']
    answer = json.loads(data['answer'])
    context = data['context']
    return reward_model(prompt, answer[0], context=context.copy() if context else None), reward_model(prompt, answer[1], context=context)


def deviation(lhs, rhs):
    return abs(lhs - rhs) / (max(abs(lhs), abs(rhs)))

def test_reward():
    from patch import MySQL
    sum = err = 0
    sum_ = err_ = 0

    for data in MySQL.instance.select(
        'reward', 
        training=0, 
        where="json_length(answer) = 2",
        dictionary=True,
        fetch_size=1000
    ):
        sum += 1
        sum_ += 1
        try:
            score = test_instance(data)
            score_ = test_instance_with_reward(data)
            hit = score[0] > score[1]
            hit_ = score_[0] > score_[1]
            if hit == hit_:
                if score[0] != score_[0]:
                    # print(f"http://localhost/label/query.php?id={data['id']}")
                    print('deviation(score[0], score_[0]) =', deviation(score[0], score_[0]))
                if score[1] != score_[1]:
                    # print(f"http://localhost/label/query.php?id={data['id']}")
                    print('deviation(score[1], score_[1]) =', deviation(score[1], score_[1]))
            else:
                print(score)
                print(score_)
                print(f"http://localhost/label/query.php?id={data['id']}")

            if not hit:
                err += 1
                if sum:
                    print(f'acc : {(1 - err / sum) * 100}%')
            if not hit_:
                err_ += 1
                if sum_:
                    print(f'acc_: {(1 - err_ / sum_) * 100}%')
        except Exception as e:
            print(e)
            import traceback
            traceback.print_exc()
            print('id =', data['id'])
            torch.cuda.empty_cache()
            print(f"http://localhost/label/query.php?id={data['id']}")

    print(f'err : {err}')
    print(f'sum : {sum}')
    print(f'acc : {(1 - err / sum) * 100}%')

    print(f'err_: {err_}')
    print(f'sum_: {sum_}')
    print(f'acc_: {(1 - err_ / sum_) * 100}%')

# debug with MultiGPU option
if __name__ == "__main__":
    # save_weight()
    test_reward()
