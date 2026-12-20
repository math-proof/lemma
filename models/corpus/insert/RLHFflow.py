def load_data():
    import pandas as pd
    from std import listdir
    from patch.nlp.lang import detect_language
    data = []
    source = ['RLHFlow/pair_data_v2_80K_wsafety', 'RLHFlow/pair_data_v2_80K_wsafety']
    training = 4
    label = ['helpful', 'unknown']

    for file in listdir('E:/gitlab/assets/data', ext='parquet'):
        df = pd.read_parquet(file)
        for chosen, rejected, metadata in zip(df.chosen, df.rejected, df.metadata):
            lang = 'en'
            assert len(chosen) == len(rejected)
            if len(chosen) == 2:
                context = None
            else:
                history = chosen[:-2]
                assert not len(history) & 1
                assert (history == rejected[:-2]).all()

                context = []
                for prompt, answer in zip(history[::2], history[1::2]):
                    assert prompt['role'] == 'user'
                    assert answer['role'] == 'assistant'
                    context.append({
                        'prompt': prompt['content'],
                        'answer': answer['content'],
                    })

                chosen =  chosen[-2:]
                rejected =  rejected[-2:]
                assert len(chosen) == len(rejected) == 2

            text = chosen[0]['content']
            assert text == rejected[0]['content']

            assert chosen[0]['role'] == rejected[0]['role'] == 'user'
            assert chosen[1]['role'] == rejected[1]['role'] == 'assistant'

            answer = [
                chosen[1]['content'],
                rejected[1]['content'],
            ]

            data.append({
                'id': 0,
                'lang': detect_language(text),
                'label': label,
                'context': context,
                'text': text,
                'answer': answer,
                'source': source,
                'training': training,
            })

    from patch import MySQL

    rowcount = MySQL.instance.load_data('reward', data)
    # rowcount = MySQL.instance.load_data('')
    # print('rowcount = ', rowcount)
