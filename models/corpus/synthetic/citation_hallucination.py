import json, re, random

from models.corpus.synthetic.fluency import generate_reward_data_template

def transform(reference, max):
    indices = []
    for m in re.finditer('\[(\d+)\]', reference):
        indices.append(int(m.group(1)))

    size = len(indices)
    sets = {*range(1, max + 1)}
    sets -= {*indices}
    if len(sets) < size:
        sets |= {*random.sample(indices, size - len(sets))}
    new_indices = random.sample([*sets], size)
    new_indices.sort()
    if indices == new_indices:
        new_indices = [1 + i for i in indices]
    return ''.join('[%d]' % i for i in new_indices)


def generate_reward_data():
    count = 0
    context_cond = "json_type(context) = 'ARRAY' and json_type(context->'$[0]') = 'STRING'"

    for obj in generate_reward_data_template(context_cond=context_cond):
        answer = json.loads(obj['answer'])
        context = obj['context']
        if isinstance(context, str):
            context = json.loads(context)
        assert context and isinstance(context[0], str)
        # is a reference
        good_answer, = answer
        start = 0
        bad_answer = ''
        for m in re.finditer('(\[\d+\])+', good_answer):
            if start < m.start():
                bad_answer += good_answer[start: m.start()]

            bad_answer += transform(good_answer[m.start(): m.end()], len(context))
            start = m.end()

        if start < len(good_answer):
            bad_answer += good_answer[start:]

        if bad_answer == good_answer:
            continue

        answer.append(bad_answer)
        obj['answer'] = answer

        obj['source'] = [
            'citation_hallucination',
            'citation_hallucination:badcase'
        ]
        obj['text'] += ' '
        obj['training'] = 62
        obj['id'] = 0
        yield obj
        count += 1

    print(f'in {__file__}, count(data) = {count}')


if __name__ == '__main__':
    # bash run.sh models/corpus/synthetic/citation_hallucination --mysql true --limit 100000
    from models.corpus.synthetic import load_data
    from models.gpt.chat.sft import convert_prompt
    load_data([convert_prompt(obj, lang=obj['lang']) for obj in generate_reward_data()], __file__)
