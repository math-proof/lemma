import json
from models import *
from models.gpt.chat.reward import RewardModel
from models.gpt.chat.reward import repetition_penalty
from models.gpt.completion import RankListInstance


class RewardModel(RewardModel):

    def readline(self, data):
        if isinstance(data, str):
            data = json.loads(data)
        data['answer'] = data['text']
        data['text'] = ''
        yield from RankListInstance(**data).yield_from_answers(self.tokenizer)


instance = RewardModel.instance

def generate_jsonl():
    # bash run.sh models.gpt.sentiment.reward.generate_jsonl
    import std
    count = 0
    from patch import MySQL, file
    file.mkdir(instance.assets + f'data/{task}')
    with open(instance.assets + f'data/{task}/train.jsonl', mode='w') as prompt:
        for obj in MySQL.instance.select('sentiment', dictionary=True):
            print(std.json_encode(obj), file=prompt)
            count += 1

    print('count =', count)


task = 'sentiment'
# add to config.json:
# "chat_template": "{{ bos_token }}{% for message in messages %}{% set content = message['content'] %}{% if message['role'] == 'assistant' %}{% set content = content + eos_token %}{% endif %}{{ content }}{% endfor %}",
if __name__ == '__main__':
    # export CUDA_VISIBLE_DEVICES=0,1 && bash run.sh patch.cuda.test --kill
    # MODEL_NAME = 'uer/gpt2-chinese-cluecorpussmall/reward'
    MODEL_NAME = 'deepseek-ai/DeepSeek-V2-1B/reward'
    # MODEL_NAME = 'bigscience/bloom-560m/reward'
    instance.eval(
        MODEL_NAME,
        jsonl=f'data/{task}/train.jsonl',
        model_max_length=512,
        num_microbatches=8,
        reload=True,
        sort=False
    )
