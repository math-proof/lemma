from models import *
import json
from patch.core import CausalLM, DataInstance
from patch.rlhf import *

@Inject
class CausalLM:
    def readline(self, kwargs):
        text = kwargs['text']
        if isinstance(text, str):
            text = json.loads(text)
        for text in text:
            if text:
                yield from DataInstance.CausalLM(
                    '',
                    # '请生成一段情感积极正向的商品评论语句：',
                    text,
                    id=kwargs['id']
                )(self.tokenizer)
            else:
                print(f'empty data: {kwargs}')


instance = CausalLM.instance

def generate_jsonl():
    # bash run.sh models.gpt.sentiment.sft.generate_jsonl
    import std
    count = 0
    from patch import MySQL
    with open(CausalLM.assets + f'data/{task}/{algorithm}.jsonl', mode='w') as prompt:
        for obj in MySQL.instance.select(task, where="training <= 1", dictionary=True):
            obj = dict(text=json.loads(obj['text']), id=obj['id'])
            print(std.json_encode(obj), file=prompt)
            count += 1

        for obj in MySQL.instance.select('reward', lang='cn', where='json_length(answer) >= 1', dictionary=True):
            answer = json.loads(obj['answer'])
            text = []
            for answer in answer:
                if isinstance(answer, str):
                    answer = [answer]

                for answer in answer:
                    if answer:
                        text.append(answer)
                    else:
                        print(f"http://localhost/label/query.php?from[corpus]=reward&id={obj['id']}")

            obj = {
                'text': text,
                'id': obj['id']
            }
            print(std.json_encode(obj), file=prompt)
            count += 1

    print('count =', count)

task = 'completion'
algorithm = 'sft'
if __name__ == '__main__':
    # export CUDA_VISIBLE_DEVICES=0,1 && bash run.sh patch.cuda.test --kill
    # MODEL_NAME = 'uer/gpt2-chinese-cluecorpussmall/rlhf'
    MODEL_NAME = 'deepseek-ai/DeepSeek-R1-2B/sft'
    # MODEL_NAME = 'bigscience/bloom-560m/sft'
    instance.train(
        MODEL_NAME,
        jsonl=f'data/{task}/{algorithm}.jsonl',
        model_max_length=512,
        num_microbatches=8,
        lora_rank=8,
        trust_remote_code=True,
        # reload=True,
    )
