import os, torch, json, std
os.environ["WORLD_SIZE"] = "1"
from patch.core import SequenceClassification
from models.gpt.chat.sft import convert_prompt, instance

assets = SequenceClassification.assets
model_path = 'Nemotron/Llama-3.1-70B-LoRA/reward'
ignore_mismatched_sizes = True
if ignore_mismatched_sizes:
    from models.gpt.chat.reward import instance
    model = instance(
        model_path,
        device_map="auto", 
        ignore_mismatched_sizes=True
    )
    def test_instance_with_reward(prompt, answer, context=None):
        return model(prompt, answer, context=context)
else:
    model_name = assets + model_path
    from transformers import AutoModelForCausalLM, AutoTokenizer
    model = AutoModelForCausalLM.from_pretrained(model_name, torch_dtype=torch.bfloat16, device_map="auto")
    tokenizer = AutoTokenizer.from_pretrained(model_name)
    def test_instance_with_reward(prompt, answer, context=None):
        messages = []
        if context:
            for dialog in context:
                messages.append({'role': "user", "content": dialog['prompt']})
                messages.append({'role': "assistant", "content": dialog['answer']})

        messages.append({'role': "user", "content": prompt})
        messages.append({'role': "assistant", "content": answer})

        tokenized_message = tokenizer.apply_chat_template(
            messages,
            tokenize=True,
            add_generation_prompt=False,
            return_tensors="pt",
            return_dict=True
        )
        response_token_ids = model.generate(
            tokenized_message['input_ids'].cuda(),
            attention_mask=tokenized_message['attention_mask'].cuda(),
            max_new_tokens=1,
            return_dict_in_generate=True,
            output_scores=True
        )
        return response_token_ids['scores'][0][0][0].item()


def test_reward_directory():
    [*files] = std.listdir(assets + 'data/test')
    import random
    random.shuffle(files)
    for file in files:
        print('testing', os.path.basename(file))
        test_reward(file)


def test_instance(data):
    data = convert_prompt(data, data['lang'])
    prompt = data['text']
    answer = data['answer']
    if isinstance(answer, str):
        answer = json.loads(answer)
    context = data['context']
    return test_instance_with_reward(prompt, answer[0], context=context.copy() if context else None), test_instance_with_reward(prompt, answer[1], context=context)


def test_reward(file):
    from std.file import Text
    sum = err = 0

    for data in Text(file):
        data = json.loads(data)
        sum += 1
        try:
            score = test_instance(data)
            hit = score[0] > score[1]
            if not hit:
                err += 1
                if sum:
                    print(f'acc : {(1 - err / sum) * 100}%')

        except Exception as e:
            print(e)
            import traceback
            traceback.print_exc()
            print('id =', data['id'])
            torch.cuda.empty_cache()
            print(f"http://localhost/label/query.php?id={data['id']}")
            sum -= 1

    print('testing report:', os.path.basename(file))
    print(f'err : {err}')
    print(f'sum : {sum}')
    print(f'acc : {(1 - err / sum) * 100}%')


if __name__ == '__main__':
    test_reward_directory()
