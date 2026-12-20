from models.gpt.chat import ChatRLHF
from patch.rlhf.dpo import DPOEngine


class DPOEngine(ChatRLHF, DPOEngine):
    ...


instance = DPOEngine.instance

if __name__ == '__main__':
    task = 'chat'
    # algorithm = 'dpo'
    # instance.train('uer/gpt2-chinese-cluecorpussmall/dpo', reload=True, jsonl=f'data/{task}/{algorithm}.jsonl', epochs=10)
