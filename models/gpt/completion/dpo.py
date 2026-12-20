from models.gpt.completion import CompletionRLHF
from patch.rlhf.dpo import DPOEngine


class CompletionRLHF(CompletionRLHF, DPOEngine):
    epochs = 10


instance = CompletionRLHF.instance

def generate_jsonl():
    # bash run.sh models.gpt.sentiment.dpo.generate_jsonl
    import std
    count = 0
    from patch import MySQL, file
    file.mkdir(instance.assets + f'data/{task}')
    with open(instance.assets + f'data/{task}/rlhf.jsonl', mode='w') as prompt:
        for obj in MySQL.instance.select('sentiment', where="training <= 1", dictionary=True):
            print(std.json_encode(obj), file=prompt)
            count += 1

    print('count =', count)

task = 'completion'
if __name__ == '__main__':
    # export CUDA_VISIBLE_DEVICES=0,1 && bash run.sh patch.cuda.test --kill
    MODEL_NAME = 'uer/gpt2-chinese-cluecorpussmall'
    # MODEL_NAME = "meta-llama/llama3-1b"
    # MODEL_NAME = 'deepseek-ai/DeepSeek-V2-1B'
    instance.train(
        MODEL_NAME + '/rlhf',
        jsonl=f'data/{task}/rlhf.jsonl',
        model_max_length=128,
        batch_size=2,
        rules='patch.cpp.repetition_penalty',
        reload=True,
        sort=False
    )
