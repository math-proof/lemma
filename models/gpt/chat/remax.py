from models.gpt.chat import ChatRLHF
from patch.rlhf.remax import ReMaxEngine


class ChatRLHF(ChatRLHF, ReMaxEngine):
    ...


instance = ChatRLHF.instance

if __name__ == '__main__':
    # instance.train('uer/gpt2-chinese-cluecorpussmall/policy', reload=False, order='rand()', limit=10000, device=['cuda:1', 'cuda:1'])