import os, json
import random
from collections import defaultdict
import regex as re
from std.file import Text

def get_text_reference(prompt):
    context = []
    if m := re.search('(.+?)\[ref\](.*?)\[/ref\]', prompt, re.S):
        prompt = m[1].rstrip()
        referenceStr = m[2].rstrip()
        index = 0

        for m in re.finditer('\n\[(\d+)\]\.?(.+?)(?=\n\[\d+\]|$)', referenceStr, re.S):
            index += 1
            assert int(m[1]) == index, f"m[1] = {m[1]}, index = {index}"
            context.append(m[2].strip())

        # print(context)

        for i, ref in enumerate(context):
            try:
                context[i] = json.loads(ref)
            except:
                continue
    else:
        context = None

    return prompt, context

# bash run.sh models.corpus.log_api.process_directory ../assets/data/log_api/3.16

def process_directory(directory)     ->tuple[dict[str, int], int]:
    concat_data = []
    prompt2answer = defaultdict(dict)
    file_names = os.listdir(directory)

    for file_name in file_names:
        if file_name.endswith('.jsonl'):
            file_path = os.path.join(directory, file_name)
            date = directory[-5:]
            data = process_json(file_path, prompt2answer, date)
            concat_data.extend(data)

    models = [
        'patent-0.3',
        'patent-copilot-0.35',
        'ls360-0.7',
        'gpt-3.5-turbo',
        'gpt-3.5-turbo-16k',
        'gpt-3.5-turbo-1106',
        'claude-3-sonnet',
        'gpt-4-turbo'
    ]
    models = [f"{model}@{date}" for model in models]
    model2id = {model: i for i, model in enumerate(models)}

    # Order the data based on the models
    for obj in concat_data:
        indices = sorted(range(len(obj['answer'])), \
                         key=lambda index: model2id[obj['source'][index]], reverse=True)
        obj['answer'] = [obj['answer'][index] for index in indices]
        obj['source'] = [obj['source'][index] for index in indices]

    # Collect length statistics
    length_counts = defaultdict(int)
    data_sample_2048 = []
    data_sample_4096 = []

    for obj in concat_data:
        text_length = len(obj['text'])
        for threshold in [768, 1024, 1536, 2048, 2816, 3584, 4096]:
            if text_length < threshold:
                length_counts[f"len_{threshold}"] += 1
        if text_length < 4096:
            data_sample_4096.append(obj['text'])
        if 2048 < text_length < 4096:
            data_sample_2048.append(obj['text'])
        if text_length < 4352:
            length_counts['len_4352'] += 1
        else:
            length_counts['len_over_4352'] += 1

    # Sample from data
    sample_2048 = random.sample(data_sample_2048, min(50, len(data_sample_2048)))
    sample_4096 = random.sample(data_sample_4096, min(50, len(data_sample_4096)))
    for obj in sample_2048:
        print(obj)
    for obj in sample_4096:
        print(obj)
    # Print or return statistics
    len_total = len(concat_data)

    return length_counts, len_total

def process_json(file_p, prompt2answer,date):
    data = []

    for item in Text(file_p):
        item = json.loads(item)
        new_sql_data = {}
        try:
            new_sql_data['text'], new_sql_data['context'] = get_text_reference(item.pop('prompt'))
            new_sql_data['text'] = ''.join(new_sql_data['text'].strip().split())

        except Exception as e:
            print('Error:', e)
            import traceback
            traceback.print_exc()
            continue

        if new_sql_data['text'] in prompt2answer:
            new_sql_data = prompt2answer[new_sql_data['text']]
            new_sql_data['answer'].append(item['response'].strip())
            new_sql_data['source'].append(item['model']+'@'+ date)

        else:
            new_sql_data['answer'] = [item['response'].strip()]
            new_sql_data['source'] = [item['model']+'@'+ date]
            prompt2answer[new_sql_data['text']] = new_sql_data
            data.append(new_sql_data)

    for obj in data:
        seen = set()
        obj['answer'] = [x for x in obj['answer'] if not (x in seen or seen.add(x))]
        obj['source'] = [obj['source'][i] for i, x in enumerate(obj['answer'])]

    return data

if __name__ == '__main__':
    len_all = [0] * 9  # 使用列表来存储长度统计结果
    len_total_all = 0

    for path_name in os.listdir('../assets/data/log_api'):
        __path__ = f'../assets/data/log_api/{path_name}'
        result, len_total = process_directory(__path__)

        len_names = ['len_768', 'len_1024', 'len_1536', 'len_2048', \
                     'len_2816', 'len_3584', 'len_4096', 'len_4352', 'len_over_4352']
        for i, name in enumerate(len_names):
            len_all[i] += result[name]  # 累加每个长度的统计结果

        len_total_all += len_total

    # 计算平均值
    len_all_avg = [length / len_total_all for length in len_all]

    # 打印结果
    for i, length in enumerate(len_all_avg):
        print(f'{len_names[i]}_all: {length}')
# Path: models/corpus/logapi_statistic.py