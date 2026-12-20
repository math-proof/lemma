import numpy
from models.gpt.chat import ChatRLHF
from patch.rlhf.grpo import OfflineGRPOEngine
from patch.data import RankListInstance, DataInstance
from patch.parser.reward import reward_score

class OfflineGRPOEngine(ChatRLHF, OfflineGRPOEngine):

    def data_instances(self, jsonl, **kwargs):
        tokenizer = self.tokenizer
        self.task = 'reward'
        prompt_key = self.prompt_key
        group_size = self.group_size
        for obj in self.readlines(jsonl=jsonl, **kwargs):
            text = obj.pop(prompt_key)
            inst = RankListInstance(text, padding_left=True, truncate=True, **obj)
            [*data] = inst.yield_from_answers(tokenizer)
            reward = [[reward[rule.__name__] for rule in self.rules] for reward in inst.reward]
            if group_size < (num_return_sequences := len(data)):
                # Algebra/EqSub/of/Gt
                reward_idx = [*enumerate(reward_score(1, numpy.array(reward)))]
                reward_idx.sort(key=lambda args : args[1])
                Δ = num_return_sequences - group_size
                start = num_return_sequences // 2 - Δ // 2
                stop = num_return_sequences // 2 + Δ // 2
                if Δ & 1:
                    stop += 1
                del reward_idx[start:stop]
                assert len(reward_idx) == group_size
                indices = [args[0] for args in reward_idx]
                data, reward = zip(*map(lambda i: (data[i], reward[i]), indices))
            reward = self.encode_float(reward)
            # put the reward at the front of answer to facilitate data engineering
            yield DataInstance(data[0].inputs[0], labels=[reward + obj.inputs[1] for obj, reward in zip(data, reward)] if self.training else None)

instance = OfflineGRPOEngine.instance

if __name__ == '__main__':
    task = 'chat'
