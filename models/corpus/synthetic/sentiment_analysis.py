# bash run.sh models/corpus/synthetic/sentiment_analysis --mysql true --limit 100000
# bash run.sh models/corpus/update/sentiment/detect &
# source update/sentiment_analysis.sql
# bash run.sh models/corpus/update/sentiment/correct &

import random, json

def generate_sentence():
    from patch import MySQL
    sql = "select id, text from corpus.sentiment where lang = 'cn' and training < 2"
    print(sql)
    for id, text, in MySQL.instance.query(sql):
        yield id, json.loads(text)


def selections(num):
    return [chr(ord('A') + i) for i in range(num)]


def generate_solutions():
    for id, answers in generate_sentence():
        good_answer = answers[0]
        options = selections(len(answers))
        random.shuffle(answers)
        good_answer_index = answers.index(good_answer)
        bad_answer_index = random.choice([i for i in range(len(answers)) if i != good_answer_index])
        yield id, [*zip(options, answers)], options[good_answer_index], options[bad_answer_index]


def generate_prompt(id, options, good_answer, bad_answer):
    options = '\n'.join(map(lambda args: '. '.join(args), options))
    prompt = f'''从以下选项中选择一个情感最正向，最积极的句子：
{options}'''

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
            f'sentiment_analysis:{id}',
            'sentiment_analysis:badcase'
        ], 
        'training': 62,
    }


def generate_reward_data():
    count = 0
    for id, options, good_answer, bad_answer in generate_solutions():
        yield generate_prompt(id, options, good_answer, bad_answer)
        count += 1
    print(f'in {__file__}, count(data) = {count}')


if __name__ == '__main__':
    from models.corpus.synthetic import load_data
    load_data([*generate_reward_data()], __file__)
