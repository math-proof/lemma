# bash run.sh models/corpus/synthetic/compound_question_classification --mysql true --limit 100000

def generate_sentence():
    from patch import MySQL
    yield from zip(
        MySQL.instance.query(
            "select lang, text from corpus.reward where label->'$[1]' = 'compound' and training != 62"
        ), 
        MySQL.instance().query(
            "select lang, text from corpus.reward where label->'$[0]' = 'helpful' and label->'$[1]' != 'compound' and training != 62 and text not regexp '\n' order by rand()"
        )
    )


def generate_solutions():
    for compound, noncompound in generate_sentence():
        yield compound, True
        yield noncompound, False


from models.corpus.synthetic.character_counting import quotes
def generate_prompt(lang, text, is_compound):
    text = quotes(text)
    if lang == 'cn':
        prompt = f'''{text}
请问以上问句是否包含需要分别作答的两个或多个问点？（请直接回答‘是’或‘否’）'''
        if is_compound:
            good_answer = '是'
            bad_answer = '否'
        else:
            good_answer = '否'
            bad_answer = '是'
    else:
        prompt = f'''{text}
Does the question above contain two or more queries that need to be answered separately? (Please answer directly 'yes' or 'no')'''
        if is_compound:
            good_answer = 'yes'
            bad_answer = 'no'
        else:
            good_answer = 'no'
            bad_answer = 'yes'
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
            'task'
        ],
        'source': [
            'compound_question_classification',
            'compound_question_classification:badcase'
        ], 
        'training': 62,
    }


def generate_reward_data():
    count = 0
    for data, is_compound in generate_solutions():
        yield generate_prompt(*data, is_compound)
        count += 1
    print(f'in {__file__}, count(data) = {count}')


if __name__ == '__main__':
    from models.corpus.synthetic import load_data
    load_data([*generate_reward_data()], __file__)
