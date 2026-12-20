from models.gpt.completion import CompletionRLHF
from patch.rlhf.grpo import GRPOEngine


class CompletionRLHF(CompletionRLHF, GRPOEngine):
    lamda = 0.1
    epochs = 10


instance = CompletionRLHF.instance

if __name__ == '__main__':
    task = 'completion'
    MODEL_NAME = 'uer/gpt2-chinese-cluecorpussmall'
    # bash run.sh models.gpt.sentiment.classifier.generate_prompt_jsonl
    # export CUDA_VISIBLE_DEVICES=0,1 && bash run.sh patch.cuda.test --kill
    instance.train(
        MODEL_NAME + '/rlhf',
        jsonl=f'data/{task}/rlhf.jsonl',
        model_max_length=128,
        batch_size=8,
        rules='patch.cpp.repetition_penalty',
        reload=True,
        sort=False
    )


