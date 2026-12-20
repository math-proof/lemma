import random, std, regex as re
from collections import defaultdict

def generate_sentence():
    from patch import MySQL
    sql = "select text from corpus.reward where lang = 'en' and text not regexp '[^a-zA-Z ,.]' order by rand() limit 10000"
    print(sql)
    for [text] in MySQL.instance.query(sql):
        yield text.lower()


def generate_solutions():
    for text in generate_sentence():
        words = re.findall('[a-zA-Z]+', text)
        leadingLetterCount = defaultdict(int)
        for word in words:
            leadingLetterCount[word[0]] += 1

        leadingLetter, good_answer = max(leadingLetterCount.items(), key=lambda x: x[1])
        if random.randrange(0, 2):
            bad_answer = good_answer + 1
        else:
            bad_answer = good_answer - 1
            if not bad_answer:
                good_answer + 1

        lang, = random.sample([
            'en', 'cn'
        ], 1)

        yield lang, text, leadingLetter, good_answer, bad_answer


from models.corpus.synthetic.character_counting import 共有, 共计, in_all, quotes

def generate_prompt(lang, text, leadingLetter, good_answer, bad_answer):
    text = quotes(text)
    leadingLetter = quotes(leadingLetter)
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

            开头, = random.sample([
                '开头',
                '作为首字母',
                '打头',
                '开始',
            ], 1)

            if random.randrange(0, 2):
                prompt = f'{text}\n以上{语句}{共有(False)}多少个{单词}是以字母{leadingLetter}{开头}的？'
            else:
                prompt = f'以下{语句}{共有(False)}多少个{单词}是以字母{leadingLetter}{开头}的？\n{text}'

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

            start, = random.sample([
                'start',
                'begin',
            ], 1)

            if random.randrange(0, 2):
                prompt = f"{how} many {words} {start} with the letter {leadingLetter} in the sentence below?:\n{text}"
            else:
                prompt = f"{text}\n{how} many {words} {start} with the letter {leadingLetter} in the sentence above?"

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
            'count_starting_letters',
            'count_starting_letters:badcase'
        ], 
        'training': 62,
    }


def generate_reward_data():
    count = 0
    for lang, text, leadingLetter, good_answer, bad_answer in generate_solutions():
        yield generate_prompt(lang, text, leadingLetter, good_answer, bad_answer)
        count += 1
    print(f'in {__file__}, count(data) = {count}')


if __name__ == '__main__':
    from models.corpus.synthetic import load_data
    load_data([*generate_reward_data()], __file__)
