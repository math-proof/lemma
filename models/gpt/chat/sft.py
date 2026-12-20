import json, std, torch, numpy, re, os
from collections import defaultdict
from models import *
from patch.core import CausalLM
from patch.rlhf import *
from patch import __set__, Inject
from std.format import *
from models.gpt.chat.synthetic.rl import test_reward


@Inject
class CausalLM:
    debug = True
    init_rules = RLHFEngine.init_rules

    def readline(self, kwargs, **extra_kwargs):
        prompt = kwargs.get(self.prompt_key)
        if messages := kwargs.get('messages'):
            if isinstance(messages, dict):
                messages = [messages]
            if prompt:
                prompt = messages + [{'role' : 'user', 'content': prompt}]
        if answer := kwargs.get('answer'):
            answer = kwargs['answer']
            while isinstance(answer, list):
                answer = answer[0]
            kwargs['prompt'] = prompt
            kwargs['answer'] = answer
        yield from self.tokenizer.readline(**kwargs, **extra_kwargs)

    def setup(self):
        CausalLM.setup.__func__(self)
        if self.is_distributed and isinstance(self.model, DistributedDataParallel):
            @__set__(DistributedDataParallel)
            def generate(self, *args, **kwargs):
                return self.module.generate(*args, **kwargs)

            @__set__(DistributedDataParallel)
            @property
            def generation_config(self):
                return self.module.generation_config

        if not self.training:
            self.init_rules()
            if self.rules:
                if self.data_parallel_group:
                    this = self.init_generation()
                    this.sequence_parallel = False
                self.init_generation_config()
                @__set__(self.__class__)
                @property
                def padding_input(self):
                    return self.padding_func(self.tokenizer.pad_token_id, -1, tensor_model_parallel_size=0)

    # unset WORLD_SIZE NPROC_PER_NODE RANK MASTER_ADDR MASTER_PORT
    # CUDA_VISIBLE_DEVICES=0,1,2,3,4,5,6,7 bash run.sh models.gpt.chat.sft.make_experience --filename puzzle_24
    # VLLM_WORKER_MULTIPROC_METHOD=spawn bash run.sh models.gpt.chat.sft.rollout --model-name openai-mirror/gpt-oss-20b-saved --model-max-length 4096 --task arithmetics --num-return-sequences 1 --gpu-memory-utilization 0.9 --log rollout-vllm-20b-saved &
    # VLLM_WORKER_MULTIPROC_METHOD=spawn bash run.sh models.gpt.chat.sft.rollout --model-name openai-mirror/gpt-oss-20b --model-max-length 16384 --task puzzle_24 --num-return-sequences 1 --gpu-memory-utilization 0.9 --log rollout-vllm &
    # bash run.sh models.gpt.chat.sft.rollout --model-name openai-mirror/gpt-oss-20b-saved --model-max-length 16384 --task puzzle_24 --num-return-sequences 1 --log rollout-hf-saved &
    # CUDA_VISIBLE_DEVICES=0,1,2,3 bash run.sh models.gpt.chat.sft.test_ref --model-name Qwen/Qwen3-8B          --model-max-length 16384 --task puzzle_24 --num-return-sequences 1 &
    # CUDA_VISIBLE_DEVICES=4,5,6,7 bash run.sh models.gpt.chat.sft.rollout --model-name Qwen/Qwen3-8B/offline_grpo --model-max-length 16384 --task puzzle_24 --num-return-sequences 1 &
    # CUDA_VISIBLE_DEVICES=0,1,2,3 bash run.sh models.gpt.chat.sft.rollout --gpu-memory-utilization 0.45 --model-name LLM-Research/Llama-3.2-1B-Instruct/grpo --model-max-length 1024 --task arithmetics --num-return-sequences 1 &
    def eval(self, file=None):
        if not self.rules:
            return CausalLM.eval.__func__(self)
        kwargs = self.kwargs
        shuffle = kwargs.pop('shuffle', False)
        dataset = self.load_data_cached(self.cache_path, sort=kwargs.pop('sort', True))
        if shuffle:
            dataset.shuffle()
        accuracy = 0
        scores = 0
        count = 0
        streamer = self.streamer
        tokenizer = self.tokenizer
        for [prompts] in dataset:
            input_ids = self.generate(prompts.cuda(), streamer=streamer)
            if self.tensor_model_parallel_rank or not self.is_pipeline_last_stage:
                continue
            answers = input_ids[:, prompts.shape[1]:]
            last_token_id = answers[:, -1]
            has_ended = (last_token_id == tokenizer.eos_token_id) | (last_token_id == tokenizer.pad_token_id)
            answers = [tokenizer.rstrip(answer) for answer in tokenizer.batch_decode(answers, False)]
            final_answer = []
            for answer, has_ended in zip(answers, has_ended):
                if has_ended:
                    answer = rstrip(answer, tokenizer.eos_token)
                final_answer.append(answer)
            if self.model.config.model_type == 'gpt_oss':
                for i, answer in enumerate(final_answer):
                    if m := re.search(re.escape('<|start|>assistant<|channel|>final<|message|>') + '(.+)$', answer, re.S):
                        answer = m[1]
                    final_answer[i] = answer.strip()
            messages = tokenizer.batch_detokenize(prompts.tolist())
            prompts = [messages[1]['content'] for messages in messages]
            verbose = not self.data_parallel_rank
            reward, rewardList = zip(*[test_reward(prompt, answer, self.rules, verbose) for prompt, answer in zip(prompts, final_answer)])
            scores += sum(reward)
            accuracy += (numpy.array(reward) > 0).sum()
            count += len(reward)
            self.log_status_quo(accuracy, count, scores)
            if file is not None:
                # jq -c 'select(any(.reward[]?; . > 0)) | .reward' grpo.jsonl | wc -l
                data = [
                    {
                        'context': messages[:-1],
                        'prompt': prompt,
                        'answer': answer,
                        'reward': rewardList
                    }
                    for messages, prompt, answer, rewardList in zip(messages, prompts, answers, reward, rewardList)
                ]
                if self.data_parallel_size > 1:
                    data = self.gather_object(data, ParallelState.data_parallel.first_rank, ParallelState.data_parallel.group)
                for data in data:
                    print(std.json_encode(data), file=file, flush=True)

    def log_status_quo(self, accuracy, count, scores):
        if self.data_parallel_size > 1:
            accuracy = self.all_reduce(torch.tensor(accuracy, dtype=torch.int).cuda(), group=self.data_parallel_group)
            count = self.all_reduce(torch.tensor(count, dtype=torch.int).cuda(), group=self.data_parallel_group)
            scores = self.all_reduce(torch.tensor(scores, dtype=torch.float).cuda(), group=self.data_parallel_group)

        if not self.data_parallel_rank:
            print(f'{Fore.BLUE}accuracy = {accuracy / count * 100:2.2f}%{Style.RESET_ALL}\t{Fore.BLUE}average reward = {scores / count}{Style.RESET_ALL}')


instance = CausalLM.instance

prompt_reference = {
    'en': '''%s
References:
%s

Please answer the question above based on the References provided. Your answer should be organized, with no fabricated facts or information unrelated to the question per se. If you provide results from the given References, please attach the source number of related Reference information at the end of the sentence, such as: %s. If there is no relevant answer in the given References, please provide an answer to the question yourself.''',
    'cn': '''%s
参考信息：
%s

请根据给定参考信息回答以上问题，答案要有条理，不要编造事实或输出跟问题无关的信息，如果你提供的结果来自参考信息，请在语句结尾处附上来源参考信息的编号，如：%s。如果参考信息中没有相关内容，请自行给出问题的答案。''',
}

indicesStr = [None, '[1]', '[1][2]', '[1][3]', '[1][3][4]']
def referenceStr(text, reference, lang):
    return prompt_reference[lang] % (
        text, 
        '\n'.join(map(
            lambda args: ' '.join(args),
            zip(
                map(lambda i: f'[{i + 1}]', range(len(reference))),
                map(lambda ref: ref if isinstance(ref, str) else std.json_encode(ref), reference)
            )
        )),
        indicesStr[min(len(reference), 4)]
    )


def convert_prompt(data, lang):
    text = data['text']
    context = data['context']
    if isinstance(context, str):
        context = json.loads(context)

    if context:
        if isinstance(context[0], dict) and 'answer' in context[0]:
            # is a dialog
            last = context[-1]
            if 'reference' in last and 'answer' not in last:
                context.pop()
                text = referenceStr(text, last['reference'], lang)

            messages = []
            for message in context:
                if 'reference' in message:
                    message['prompt'] = referenceStr(message['prompt'], message['reference'], lang)
                    del message['reference']
                else:
                    messages += [
                        {'role': 'user', 'content': message['prompt']},
                        {'role': 'assistant', 'content': message['answer']},
                    ]
            context = messages
        else:
            # is a reference
            text = referenceStr(text, context, lang)
            context = None
        data['text'] = text

    data['context'] = context
    return data

def yield_from_sft_data(lang, order=None):
    from models.corpus.synthetic.fluency import trusted_sources
    from patch import MySQL
    logic_or = [
        f"source->'$[0]' in {trusted_sources}",
        f"source->'$[0][0]' in {trusted_sources}",
        "json_length(answer) = 1"
    ]
    logic_and = [
        f"lang = '{lang}'",
        "training < 2",
        "context regexp 'null'",
        "(%s)" % ' or '.join(logic_or)
    ]
    where = ' and '.join(logic_and)

    for obj in MySQL.instance.select('reward', where=where, dictionary=True, order=order, limit=500000):
        answer = json.loads(obj['answer'])
        if not answer:
            continue

        if len(answer) > 1:
            source = json.loads(obj['source'])
            source = source[0]
            if isinstance(source, list):
                source = source[0]
                if source not in trusted_sources:
                    continue

            del answer[1:]
        obj['answer'] = answer
        obj = convert_prompt(obj, lang)
        obj['prompt'] = obj.pop('text')
        yield obj

def generate_from_rlhf(folder='data/chat/offline'):
    # bash run.sh models.gpt.chat.sft.generate_from_rlhf
    from patch.core import PatchModel
    assets = PatchModel.assets
    folder = assets + folder
    count = 0
    eos_token = '<|return|>', '<|im_end|>', '<|eot|>', '</s>'
    eos_token = [re.escape(token) for token in eos_token]
    eos_token = '(.*)(%s)' % '|'.join(eos_token) + '$'
    with open(assets + 'data/chat/rft.jsonl', mode='w') as file:
        for path in std.listdir(folder):
            with open(path, encoding='utf-8') as f:
                for line in f:
                    data = json.loads(line) 
                    if 'text' in data:
                        data['prompt'] = data.pop('text')
                    value_verifier = [reward['value_verifier'] for reward in data['reward']]
                    index = std.argmax(value_verifier)
                    if value_verifier[index] <= 0:
                        continue
                    answer = data['answer'][index]
                    if m := re.search(eos_token, answer, re.S):
                        answer = m[1]
                    answer = re.sub(re.escape('<|channel|>analysis<|message|>') + r'(.*?)' + re.escape('<|end|>'), "# Analysis:\n\\1\n", answer, flags=re.S)
                    answer = re.sub(re.escape('<|start|>assistant<|channel|>final<|message|>'), "# Final Answer:\n", answer)
                    data['answer'] = answer,
                    del data['reward']
                    count += 1
                    print(std.json_encode(data), file=file)
    print(f'finish with {folder}, count = {count}')
    exit()

def generate_jsonl():
    # bash run.sh models.gpt.chat.sft.generate_jsonl
    from patch.core import PatchModel
    assets = PatchModel.assets
    lang_count = defaultdict(int)
    with open(assets + 'data/chat/sft.jsonl', mode='w') as file:
        for lang in ('cn', 'en'):
            for obj in yield_from_sft_data(lang, order='rand()'):
                lang_count[obj['lang']] += 1
                print(std.json_encode(obj), file=file)

    sft_count = 0
    for lang, count in lang_count.items():
        print('lang =', lang, 'count =', count)
        sft_count += count
    print('sft_count =', sft_count)


if __name__ == '__main__':
    model = instance('Qwen/Qwen3-3B/sft-tp8', model_max_length=256)
    response = model('who are you', do_sample=True)
    print(response)
    os.environ['NVTE_FLASH_ATTN'] = '0'
    instance.eval(
        # 'mistralai/Mixtral-8x0.5B/sft',
        # 'Qwen/Qwen3-0.6B',
        # 'openai-mirror/gpt-oss-4b'
        # 'Qwen/Qwen2.5-0.5B-Instruct',
        'openai-mirror/gpt-oss-20b/sft',
        # 'Qwen/Qwen3-8B/offline_grpo', 
        num_return_sequences=1, 
        model_max_length=1024,
        # model_max_length=16384, 
        jsonl=f'data/chat/math/arithmetics.jsonl',
        device_map='auto',
        # config={
        #     "sliding_window": 128,
        #     "layer_types": [
        #         "sliding_attention",
        #         "full_attention",
        #     ] * 14,
        # },
        # tokenizer_kwargs={
        #     'enable_thinking': False
        # },
        rules=["models.gpt.chat.synthetic.rl.value_verifier", "models.gpt.chat.synthetic.rl.answer_format", "patch.cpp.repetition_penalty", "patch.nlp.lang.language_consistency"],
        training=0,
    )