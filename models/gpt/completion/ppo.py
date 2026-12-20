from models.gpt.completion import CompletionRLHF
from patch.rlhf.ppo import PPOEngine


class CompletionRLHF(CompletionRLHF, PPOEngine):
    ...


instance = CompletionRLHF.instance


if __name__ == '__main__':
    task = 'completion'
    MODEL_NAME = 'uer/gpt2-chinese-cluecorpussmall'
    instance.train(
        MODEL_NAME + '/rlhf',
        jsonl=f'data/{task}/rlhf.jsonl',
        model_max_length=128,
        batch_size=8,
        rules='patch.cpp.repetition_penalty',
        reload=True,
        sort=False
    )
