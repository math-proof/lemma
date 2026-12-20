from models import *
import json, traceback, torch, os
from torch import nn
from std import computed
from patch.core import SequenceClassification
from patch.data import RankListInstance
from transformers import CONFIG_NAME


class RewardModel(SequenceClassification):
    epochs = 2

    def forward(self, input_ids):
        batch_size, rank_length, seq_length = input_ids.shape
        input_ids_new = input_ids.view(-1, seq_length)

        if hasattr(input_ids, 'next'):
            next = input_ids.next
            if next is not None:
                next = next.view(-1, next.shape[-1])
            input_ids_new.next = next
        logits = super().forward(input_ids_new)
        if self.is_pipeline_last_stage:
            logits = logits.squeeze().view(batch_size, rank_length)
        return logits

    @torch.no_grad()
    def __call__(self, text, answer, context=None):
        if isinstance(answer, str):
            answer = [answer]

        inst, = RankListInstance(
            text,
            answer,
            context=context,
            truncate=True
        ).yield_from_answers(self.tokenizer)
        input_ids = inst.inputs
        # print('decode(input_ids) =', self.tokenizer.batch_decode(input_ids))
        if len(input_ids) > 1:
            input_ids = self.padding_input(input_ids)
        input_ids = torch.tensor(input_ids, dtype=torch.int)

        if self.device:
            input_ids = input_ids.to(self.device)

        try:
            score = self.model(
                input_ids, 
                attention_mask=self.mask(input_ids)
            ).logits.squeeze()
        except Exception as e:
            print(e)
            self.empty_cache()
            traceback.print_exc()
            return float('nan')
        score = score.float()
        if len(answer) > 1:
            return score.tolist()
        return score.item()

    def readline(self, data):
        if isinstance(data, str):
            data = json.loads(data)
        yield from RankListInstance(**data, verbose_bias=True).yield_from_answers(self.tokenizer)

    def loss(self, logits, weight):
        # https://arxiv.org/pdf/2203.02155#page=8
        accepted_logits, rejected_logits = logits[:, 0], logits[:, 1]
        return -nn.functional.logsigmoid(torch.clamp(accepted_logits - rejected_logits, max=0.01)) * weight

    def accuracy(self, logits, _):
        # accepted score is strictly greater than the rejected one
        accepted_logits, rejected_logits = logits[:, 0], logits[:, 1]
        return accepted_logits > rejected_logits

    @computed
    def id2label(self):
        model_path = self.model_path if os.path.exists(self.model_path + CONFIG_NAME) else self.pretrained_model + '/'
        with open(model_path + CONFIG_NAME, 'r') as file:
            config = json.load(file)
        if 'id2label' in config:
            return config['id2label']
        if 'num_labels' in config:
            return {i: f'LABLE_{i}' for i in range(config['num_labels'])}
        return {0: 'accepted'}


instance = RewardModel.instance


def render(prompt, answer, context=None):
    inputs = [
        {"role": "user", "content": prompt}, 
        {"role": "assistant", "content": answer}
    ]
    # score the messages
    if context:
        assert isinstance(context, list)
        history = []
        for message in context:
            match message:
                case {"prompt": prompt, "answer": answer}:
                    history += [
                        {"role": "user", "content": prompt},
                        {"role": "assistant", "content": answer}
                    ]
                case _:
                    raise ValueError("Invalid context")

        inputs = history + inputs

    return inputs


def generate_jsonl():
    # bash run.sh models.gpt.chat.reward.generate_jsonl
    from patch.core import PatchModel
    from patch import MySQL
    import std
    train_count = 0
    eval_count = 0
    assets = PatchModel.assets

    def generate_reward_data():
        for obj in MySQL.instance.select('reward', where="training < 5 and json_length(answer) > 1 and label not regexp 'error'", dictionary=True):
            yield convert_prompt(obj, lang=obj['lang'])

        # from models.corpus.synthetic.fluency import generate_reward_data
        # for obj in generate_reward_data():
            # yield convert_prompt(obj, lang=obj['lang'])

        from models.corpus.synthetic.citation_hallucination import generate_reward_data
        for obj in generate_reward_data():
            yield convert_prompt(obj, lang=obj['lang'])

        from models.corpus.synthetic.prime_factorization import generate_reward_data
        yield from generate_reward_data()

        from models.corpus.synthetic.character_counting import generate_reward_data
        yield from generate_reward_data()

        from models.corpus.synthetic.word_counting import generate_reward_data
        yield from generate_reward_data()

        from models.corpus.synthetic.leading_letter_counting import generate_reward_data
        yield from generate_reward_data()

        from models.corpus.synthetic.Chinese_word_segmentation import generate_reward_data
        yield from generate_reward_data()

        # from models.corpus.synthetic.codon_relation_extraction import generate_reward_data
        # yield from generate_reward_data()

        from models.corpus.synthetic.qa_classification import generate_reward_data
        yield from generate_reward_data()

        from models.corpus.synthetic.sentiment_analysis import generate_reward_data
        yield from generate_reward_data()

    from std.file import mkdir
    mkdir(assets + f'data/{task}')
    with open(assets + f'data/{task}/reward-train.jsonl', mode='w') as reward_file, open(assets + f'data/{task}/reward-eval.jsonl', mode='w') as eval_file:
        for obj in generate_reward_data():
            if obj['training']:
                file = reward_file
                train_count += 1
            else:
                file = eval_file
                eval_count += 1
            print(std.json_encode(obj), file=file)

    print('train_count =', train_count)
    print('eval_count =', eval_count)


def test():
    # bash run.sh models.gpt.reward.classifier.reward_test
    import random
    reward = instance(f'{MODEL_NAME}/reward')
    # from patch import MySQL
    # for obj in MySQL.instance.select('reward', training=1, where='json_length(answer) = 2', dictionary=True, limit=100):
    from std.file import Text
    [*data] = Text(instance.assets + f'data/{task}/reward-eval.jsonl')
    random.shuffle(data)
    data = data[:100]
    for obj in data:
        obj = json.loads(obj)
        text = obj['text']
        answer = obj['answer']
        if isinstance(answer, str):
            answer = json.loads(answer)

        print('prompt =', text)
        print('answers:')
        for answer in answer:
            if not isinstance(answer, list):
                answer = [answer]
            for answer in answer:
                score = reward(text, answer, logit=True)
                print("%2.3f =" % score, answer)
        print()


task = 'chat'
MODEL_NAME = ''

# add to config.json for llama2 models:
# "chat_template": "{% for message in messages %}{% set content = message['content'] %}{% if message['role'] == 'user' %}{% set content = content + bos_token %}{% else %}{% set content = content + eos_token %}{% endif %}{{ content }}{% endfor %}",
if __name__ == '__main__':
    # generate_jsonl()
    task = 'chat'
    MODEL_NAME = 'RLHFlow/Llama3-8B-v0.6'
    # bash run.sh models.gpt.sentiment.classifier.generate_prompt_jsonl
    # export CUDA_VISIBLE_DEVICES=0,1 && bash run.sh patch.cuda.test --kill
    instance.eval(
        MODEL_NAME + '/reward',
        jsonl=f'data/{task}/reward-eval.jsonl',
        model_max_length=4096,
        batch_size=2,
        reload=True,
        sort=False
    )

