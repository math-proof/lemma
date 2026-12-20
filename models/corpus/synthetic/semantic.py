import std, json
from patch.nlp.lang import detect_language
from patch import MySQL
from std.http import json_post

def usefulness(prompt, answer):
    lang = detect_language(prompt)
    if lang == 'cn':
        prompt = f"# **用户提问**\n{prompt}\n# **参考资料**\n{answer}\n# 任务\n请问**参考资料**是否有助于解答**用户提问**？（请直接给出：是或否）"
        answer = ['是', '否']
    else:
        prompt = f"# **User Question**\n{prompt}\n# **Reference Information**\n{answer}\n# Task\nIs the **Reference Information** useful in answering the **User Question**? (please reply: Yes or No)"
        answer = ['Yes', 'No']
    result = []
    for answer in answer:
        result.append(json_post(
            'http://localhost/RLHFlow/Llama3-8B-v0.1/reward',
            {
                'lang' : lang,
                'prompt': prompt,
                'answer': answer,
            }
        ))
    return result[0] > result[1]

# bash run.sh models/corpus/synthetic/semantic/determine_relevance &
def determine_relevance():
    from patch import MySQL
    [*query_ids] = MySQL.instance.query("select query_id from corpus.`dureader-retrieval-ranking` where !JSON_CONTAINS_PATH(negative_passages, 'all', '$[*].useful')")
    for [query_id] in query_ids:
        [[query_id, query, positive_passages, negative_passages]] = MySQL.instance.select('dureader-retrieval-ranking', query_id=query_id)
        print(f'processing {query_id} : {query}')
        positive_passages = json.loads(positive_passages)
        for passage in positive_passages:
            passage['useful'] = usefulness(query, passage['text'])
        negative_passages = json.loads(negative_passages)
        for passage in negative_passages:
            passage['useful'] = usefulness(query, passage['text'])
        sql = '''
update 
    corpus.`dureader-retrieval-ranking`
set 
    positive_passages = %s, 
    negative_passages = %s
where 
    query_id = %s
'''
        rowcount = MySQL.instance.executemany(sql, [(std.json_encode(positive_passages), std.json_encode(negative_passages), query_id)])
        print('rowcount =', rowcount)

def determine_relevance_seek():
    [*query_ids] = MySQL.instance.query("select id from corpus.`reward` where !JSON_CONTAINS_PATH(context, 'one', '$.useful') and training = 22")
    for [id] in query_ids:
        [obj] = MySQL.instance.select('reward', id=id, dictionary=True)
        text = obj['text']
        context = obj['context']
        context = json.loads(context)
        database = context['database']
        print(f'processing {id} : {text}')
        useful = []
        for passage in database:
            useful.append(usefulness(text, passage['text']))
        sql = '''
update 
    corpus.reward
set 
    context = json_update
    negative_passages = %s
where 
    query_id = %s
'''
        rowcount = MySQL.instance.executemany(sql, [(std.json_encode(positive_passages), std.json_encode(negative_passages), query_id)])
        print('rowcount =', rowcount)

if __name__ == '__main__':
    determine_relevance_seek()
    # from models.corpus.synthetic import load_data
    # load_data([*generate_reward_data()], __file__)
