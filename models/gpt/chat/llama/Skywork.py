from models import *
import torch, json

from transformers import AutoModelForSequenceClassification, AutoTokenizer
from patch.core import SequenceClassification

# Load model and tokenizer
device = "cuda:0"
assets = SequenceClassification.assets
model_name = assets + "Skywork/Llama-3.1-8B-v0.2/reward"
rm = AutoModelForSequenceClassification.from_pretrained(
    model_name,
    torch_dtype=torch.bfloat16,
    device_map=device,
    attn_implementation="flash_attention_2",
    num_labels=1,
)

rm_tokenizer = AutoTokenizer.from_pretrained(model_name)

def test():
    prompt = "Jane has 12 apples. She gives 4 apples to her friend Mark, then buys 1 more apple, and finally splits all her apples equally among herself and her 2 siblings. How many apples does each person get?"
    response1 = "1. Jane starts with 12 apples and gives 4 to Mark. 12 - 4 = 8. Jane now has 8 apples.\n2. Jane buys 1 more apple. 8 + 1 = 9. Jane now has 9 apples.\n3. Jane splits the 9 apples equally among herself and her 2 siblings (3 people in total). 9 ÷ 3 = 3 apples each. Each person gets 3 apples."
    response2 = "1. Jane starts with 12 apples and gives 4 to Mark. 12 - 4 = 8. Jane now has 8 apples.\n2. Jane buys 1 more apple. 8 + 1 = 9. Jane now has 9 apples.\n3. Jane splits the 9 apples equally among her 2 siblings (2 people in total). 9 ÷ 2 = 4.5 apples each. Each person gets 4 apples."

    conv1 = [{"role": "user", "content": prompt}, {"role": "assistant", "content": response1}]
    conv2 = [{"role": "user", "content": prompt}, {"role": "assistant", "content": response2}]

    # Format and tokenize the conversations
    # If you use `tokenize=False` with `apply_chat_template` and `tokenizer()` to tokenize the conversation,
    # remeber to remove the duplicated BOS token.
    conv1_tokenized = rm_tokenizer.apply_chat_template(conv1, return_tensors="pt").to(device)
    conv2_tokenized = rm_tokenizer.apply_chat_template(conv2, return_tensors="pt").to(device)

    # Get the reward scores
    with torch.no_grad():
        score1 = rm(conv1_tokenized).logits[0][0].item()
        score2 = rm(conv2_tokenized).logits[0][0].item()
    print(f"Score for response 1: {score1}")
    print(f"Score for response 2: {score2}")

    # Output:
    # Score for response 1: 12.625
    # Score for response 2: -15.25

from models.gpt.chat.sft import convert_prompt
from models.gpt.chat.reward import instance, render

def score(prompt, answer, context=None):
    inputs = rm_tokenizer.apply_chat_template(
        render(prompt, answer, context), 
        return_tensors="pt"
    ).to(device)
    with torch.no_grad():
        return rm(inputs).logits[0][0].item()


def test_instance(data):
    data = convert_prompt(data.copy(), data['lang'])
    prompt = data['text']
    answer = json.loads(data['answer'])
    context = data['context']
    return score(prompt, answer[0], context=context), score(prompt, answer[1], context=context)


def test_instance_with_reward(data):
    reward_model = instance('Skywork/Llama-3.1-8B-v0.2/reward', device='cuda:1')
    data = convert_prompt(data.copy(), data['lang'])
    prompt = data['text']
    answer = json.loads(data['answer'])
    context = data['context']
    return reward_model(prompt, answer[0], context=context.copy() if context else None), reward_model(prompt, answer[1], context=context)

def deviation(lhs, rhs):
    return abs(lhs - rhs) / (max(abs(lhs), abs(rhs)))

def test_reward():
    from patch import MySQL
    sum = err = 0
    sum_ = err_ = 0

    for data in MySQL.instance.select(
        'reward', 
        training=0, 
        where="json_length(answer) = 2",
        dictionary=True
    ):
        sum += 1
        sum_ += 1
        try:
            score = test_instance(data)
            score_ = test_instance_with_reward(data)
            hit = score[0] > score[1]
            hit_ = score_[0] > score_[1]
            if hit == hit_:
                if score[0] != score_[0]:
                    # print(f"http://localhost/label/query.php?id={data['id']}")
                    print('deviation(score[0], score_[0]) =', deviation(score[0], score_[0]))
                if score[1] != score_[1]:
                    # print(f"http://localhost/label/query.php?id={data['id']}")
                    print('deviation(score[1], score_[1]) =', deviation(score[1], score_[1]))
            else:
                print(score)
                print(score_)
                print(f"http://localhost/label/query.php?id={data['id']}")

            if not hit:
                err += 1
                if sum:
                    print(f'acc : {(1 - err / sum) * 100}%')
            if not hit_:
                err_ += 1
                if sum_:
                    print(f'acc_: {(1 - err_ / sum_) * 100}%')
        except Exception as e:
            print(e)
            import traceback
            traceback.print_exc()
            print('id =', data['id'])
            torch.cuda.empty_cache()
            print(f"http://localhost/label/query.php?id={data['id']}")

    print(f'err : {err}')
    print(f'sum : {sum}')
    print(f'acc : {(1 - err / sum) * 100}%')

if __name__ == "__main__":
    # test()
    test_reward()
    # pipeline()