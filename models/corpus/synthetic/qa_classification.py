
def generate_sentence():
    from patch import MySQL
    sql = "select text, label from corpus.qatype"
    print(sql)
    yield from MySQL.instance.query(sql)


def selections(num):
    return [chr(ord('A') + i) for i in range(num)]


def generate_solutions():
    for text, label in generate_sentence():
        good_answer = '是' if label == 'QUERY' else '否'
        bad_answer = '否' if label == 'QUERY' else '是'
        yield text, good_answer, bad_answer


from models.corpus.synthetic.character_counting import quotes
def generate_prompt(text, good_answer, bad_answer):
    text = quotes(text)
    prompt = f'''{text}
以上语句截取自某对话记录，请判断该语句是否明确存在想从对方咨询信息的意图：（请回答‘是’或‘否’）'''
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
            'qatype',
            'qatype:badcase'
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
