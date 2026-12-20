import json, random

from patch.nlp.deform import deform
def augment(answer_good):
    # data augmentation:
    answer_bad = deform(answer_good)
    assert answer_good != answer_bad
    return answer_bad


training_cond = 'training in (1, 2)'
trusted_sources = 'human', 'gpt-4-turbo', 'gpt-4o', 'deepseek-chat', 'gpt-4o-2024-11-20'
def generate_reward_data_template(context_cond=''):
    from patch import MySQL
    if context_cond:
        context_cond = f" and {context_cond}"
        limit = None
    else:
        limit = 10000

    yield from MySQL.instance.select(
        'reward', 
        where=f"{training_cond} and json_length(answer) = 1 and json_type(answer->'$[0]') = 'STRING' {context_cond}",
        dictionary=True,
        limit=limit
    )
    sql = f"select id, lang, text, context, label, training, json_array(source->'$[0]') as source, json_array(answer->'$[0]') as answer from reward where {training_cond} and json_length(answer) > 1 and source->'$[0]' in {trusted_sources} {context_cond}"
    print(sql)
    yield from MySQL.instance.query(sql, dictionary=True, limit=limit)
    sql = f"select id, lang, text, context, label, training, json_array(source->'$[0][0]') as source, json_array(answer->'$[0][0]') as answer from reward where {training_cond} and json_length(answer) > 1 and source->'$[0][0]' in {trusted_sources} {context_cond}"
    print(sql)
    yield from MySQL.instance.query(sql, dictionary=True, limit=limit)


def generate_reward_data():
    count = 0    

    def generate_reward_data():
        yield from generate_reward_data_template(context_cond="json_type(context) != 'ARRAY'")
        yield from generate_reward_data_template(context_cond="json_type(context) = 'ARRAY' and json_type(context->'$[0]') != 'STRING'")

    for obj in generate_reward_data():
        # take only 20% of the data
        if random.random() > 0.20:
            continue

        answer = json.loads(obj['answer'])
        context = obj['context']
        if isinstance(context, str):
            context = json.loads(context)
        assert not context or isinstance(context[0], dict)
        bad_answer = augment(*answer)
        answer.append(bad_answer)
        obj['answer'] = answer

        source = json.loads(obj['source'])
        source[0] = 'fluency'
        source.append('fluency:badcase')
        obj['source'] = source
        obj['text'] += ' '
        obj['training'] = 62
        obj['id'] = 0
        yield obj
        count += 1

    print(f'in {__file__}, count(data) = {count}')


if __name__ == '__main__':
    from models.corpus.synthetic import load_data
    from models.gpt.chat.sft import convert_prompt
    load_data([convert_prompt(obj, lang=obj['lang']) for obj in generate_reward_data()], __file__)
