import random, std, regex as re


def generate_sentence():
    from patch import MySQL
    sql = "select text, segment from corpus.segment where lang = 'cn' and char_length(text) > 10 and text not regexp '[\\da-zA-Z]' order by rand() limit 10000"
    print(sql)
    for text, segment in MySQL.instance.query(sql):
        yield text, segment


def generate_solutions():
    for text, good_answer in generate_sentence():
        bad_answer = [*good_answer]
        indices = []
        for i in range(1, len(bad_answer)):
            if bad_answer[i] == ' ' and re.search('\p{Han}', bad_answer[i - 1]):
                indices.append(i)

        if indices:
            random.shuffle(indices)
            indices = indices[:2]
            for i in indices:
                bad_answer[i], bad_answer[i - 1] = bad_answer[i - 1], bad_answer[i]

            bad_answer = ''.join(bad_answer)
            bad_answer = bad_answer.replace('  ', ' ')
            assert good_answer != bad_answer
            yield text, good_answer, bad_answer


from models.corpus.synthetic.character_counting import quotes

def generate_prompt(text, good_answer, bad_answer):
    text = quotes(text)
    if random.randrange(0, 2):
        if random.randrange(0, 2):
            prompt = '添加一些空格，将下列句子中的词语分割开：'
        else:
            prompt = '将下列中文语句进行中文分词：'

        prompt = f'{prompt}\n{text}'

    else:
        if random.randrange(0, 2):
            prompt = '添加一些空格，将以上句子中的词语分割开：'
        else:
            prompt = '将以上中文语句进行中文分词：'

        prompt = f'{text}\n{prompt}'

    return {
        'id': 0,
        'lang': 'cn',
        'context': None,
        'text': prompt,
        'answer': [
            good_answer,
            bad_answer
        ],
        'label': [
            'helpful',
            'task'
        ],
        'source': [
            'segment',
            'segment:badcase'
        ], 
        'training': 62,
    }


def generate_reward_data():
    count = 0
    for text, good_answer, bad_answer in generate_solutions():
        yield generate_prompt(text, good_answer, bad_answer)
        count += 1
    print(f'in {__file__}, count(data) = {count}')


if __name__ == '__main__':
    from models.corpus.synthetic import load_data
    load_data([*generate_reward_data()], __file__)
