from models.gpt.completion import CompletionRLHF
from patch.rlhf.rft import RFTEngine


class CompletionRLHF(CompletionRLHF, RFTEngine):
    ...


instance = CompletionRLHF.instance


if __name__ == '__main__':
    task = 'completion'
    MODEL_NAME = 'uer/gpt2-chinese-cluecorpussmall'
    instance.train(
        MODEL_NAME + '/rlhf',
        jsonl=f'data/{task}/rlhf.jsonl',
        model_max_length=128,
        batch_size=2,
        rules='patch.cpp.repetition_penalty',
        # num_microbatches=2,
        reload=True,
        sort=False
    )
