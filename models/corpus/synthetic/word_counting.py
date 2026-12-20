import random, regex as re

def generate_sentence():
    from patch import MySQL
    sql = "select text from corpus.reward where lang = 'en' and text not regexp '[^a-zA-Z ,.]' order by rand() limit 20000"
    print(sql)
    for [text] in MySQL.instance.query(sql):
        yield text


def generate_solutions():
    for text in generate_sentence():
        words = re.findall('[a-zA-Z]+', text)
        good_answer = len(words)
        if random.randrange(0, 2):
            bad_answer = good_answer + 1
        else:
            bad_answer = good_answer - 1
            if not bad_answer:
                good_answer + 1

        lang, = random.sample([
            'en', 'cn'
        ], 1)

        yield lang, text, good_answer, bad_answer


from models.corpus.synthetic.character_counting import 共有, 共计, in_all, quotes

def generate_prompt(lang, text, good_answer, bad_answer):
    text = quotes(text)
    match lang:
        case 'cn':
            单词, = random.sample([
                '单词',
                '英文单词',
            ], 1)

            语句, = random.sample([
                '语句',
                '句子',
                '英文语句',
                '英文句子',
                '英语句子',
            ], 1)

            if random.randrange(0, 2):
                prompt = f'{text}\n以上{语句}{共有(False)}多少个{单词}？'
            else:
                prompt = f'以下{语句}{共有(False)}多少个{单词}？\n{text}'

            good_answer = 共计(单词) % good_answer
            bad_answer = 共计(单词) % bad_answer
        case 'en':
            words, = random.sample([
                'words',
                'English words',
            ], 1)

            how, = random.sample([
                'how',
                'How',
            ], 1)

            if random.randrange(0, 2):
                prompt = f'{text}\n{how} many {words} does the sentence above contain?'
            else:
                prompt = f'{how} many {words} does the sentence below contain?\n{text}'

            good_answer = in_all(words if good_answer > 1 else words[:-1]) % good_answer
            bad_answer = in_all(words if bad_answer > 1 else words[:-1]) % bad_answer

    return {
        'id': 0,
        'lang': lang,
        'context': None,
        'text': prompt,
        'answer': [
            good_answer,
            bad_answer
        ],
        'label': [
            'helpful',
            'code'
        ],
        'source': [
            'count_words',
            'count_words:badcase'
        ], 
        'training': 62,
    }


def generate_reward_data():
    count = 0
    for lang, text, good_answer, bad_answer in generate_solutions():
        yield generate_prompt(lang, text, good_answer, bad_answer)
        count += 1
    print(f'in {__file__}, count(data) = {count}')


if __name__ == '__main__':
    from models.corpus.synthetic import load_data
    load_data([*generate_reward_data()], __file__)
