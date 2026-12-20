from patch.cpp import repetition_penalty
from models.gpt.chat.sft import yield_from_sft_data
import regex as re


def update_repetition():
    # bash run.sh models.corpus.update.repetition.update_repetition
    Han_count = 0
    repetition_count = 0
    sft_count = 0
    for obj in yield_from_sft_data():
        id = obj['id']
        answer, = obj['answer']
        if isinstance(answer, list):
            answer = answer[0]

        url = f"http://localhost/label/query.php?from[corpus]=reward&id={id}"
        # replacement regex: ^(?!http).*\n
        if re.search('[，。；：？！……《》“”‘’【】（）\p{Han}] +\p{Han}', answer):
            print('\p{Han} \p{Han}')
            print(url)
            Han_count += 1
        elif (peanlty := repetition_penalty(answer)) > 0.5:
            # print("repetition_penalty(answer) =", peanlty)
            # print(url)
            repetition_count += 1
        sft_count += 1

    print('Han_count =', Han_count)
    print('repetition_count =', repetition_count)
    print('sft_count =', sft_count)

if __name__ == '__main__':
    update_repetition()
