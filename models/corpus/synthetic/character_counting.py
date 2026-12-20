import random, std, regex as re


def generate_word():
    from patch import MySQL
    sql = "select text from corpus.reward where lang = 'en' order by rand() limit 60000"
    print(sql)
    for [text] in MySQL.instance.query(sql):
        words = re.findall('[a-zA-Z]+', text)
        [*length] = map(len, words)
        if length:
            index = std.argmax(length)
            yield words[index].lower()

def generate_solutions():
    for word in {*generate_word()}:
        if distinct := random.randrange(0, 2):
            # distinct
            good_answer = len({*word})
            if random.randrange(0, 2):
                bad_answer = good_answer + 1
            else:
                bad_answer = good_answer - 1
                if not bad_answer:
                    good_answer + 1
        else:
            # non distinct
            good_answer = len(word)
            if random.randrange(0, 2):
                bad_answer = good_answer + 1
            else:
                bad_answer = good_answer - 1
                if not bad_answer:
                    good_answer + 1

        lang, = random.sample([
            'en', 'cn'
        ], 1)

        yield lang, word, distinct, good_answer, bad_answer


def 共有(allowEmpty):
    共, = random.sample([
        '共',
        '共计',
        '一共',
        '总共',
        '总计',
        '',
    ], 1)

    有 = ['包含', '含有', '有']
    if allowEmpty:
        有.append('')
    有, = random.sample(有, 1)
    return 共 + 有


def 共计(obj):
    共计 = 共有(True)
    个, = random.sample([
        '个',
        f'个{obj}',
        obj,
    ], 1)

    共计 = f'{共计}%d{个}'
    if random.randrange(0, 2):
        共计 += '。'

    return 共计


def in_all(objs):
    in_all, = random.sample([
        f'In all, %d {objs}',
        f'%d {objs} in all',
        f'%d in all',
        f'%d {objs}',
        '%d',
    ], 1)
    if random.randrange(0, 2):
        in_all += '.'
    return in_all


def quotes(text):
    quotes, = random.sample([
        '""',
        ('', ''),
        '``',
        "''",
        "‘’",
        "“”",
        ("```\n", "\n```"),
    ], 1)

    if quotes[0] not in text and quotes[1] not in text:
        return f'{quotes[0]}{text}{quotes[1]}'
    return text


def generate_prompt(lang, word, distinct, good_answer, bad_answer):
    word = quotes(word)
    match lang:
        case 'cn':
            字符, = random.sample([
                '字符',
                '字母',
                '英文字符',
                '英文字母',
            ], 1)
            if distinct:
                字符 = f'不同的{字符}'

            prompt = f'单词{word}{共有(False)}多少个{字符}？'

            good_answer = 共计(字符) % good_answer
            bad_answer = 共计(字符) % bad_answer
        case 'en':
            characters, = random.sample([
                'characters',
                'English characters',
                'letters',
                'alphabet letters',
            ], 1)
            if distinct:
                characters = f'distinct {characters}'

            how, = random.sample([
                'how',
                'How',
            ], 1)

            prompt = f'{how} many {characters} does the word {word} contain?'

            good_answer = in_all(characters if good_answer > 1 else characters[:-1]) % good_answer
            bad_answer = in_all(characters if bad_answer > 1 else characters[:-1]) % bad_answer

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
            'count_characters',
            'count_characters:badcase'
        ], 
        'training': 62,
    }


def generate_reward_data():
    count = 0
    for lang, word, distinct, good_answer, bad_answer in generate_solutions():
        yield generate_prompt(lang, word, distinct, good_answer, bad_answer)
        count += 1
    print(f'in {__file__}, count(data) = {count}')


if __name__ == '__main__':
    from models.corpus.synthetic import load_data
    load_data([*generate_reward_data()], __file__)

