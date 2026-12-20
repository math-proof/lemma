import random, std, json, regex as re
from std import Object


def generate_table():
    from patch import MySQL
    sql = "select * from corpus.codon where lang = 'en' and training <= 1 limit 10000"
    print(sql)
    yield from MySQL.instance.query(sql)


from models.table.codon import BatchAhocorasickTagger


def deform_id(codon):
    indices = [i for i in range(0, len(codon))]
    assert indices
    # count = 0
    while True:
        [*trios] = random.sample(indices, min(3, len(indices)))
        ids = [codon[i]['id'] for i in trios]
        new_ids = ids.copy()
        random.shuffle(new_ids)
        if new_ids != ids:
            break
        # count += 1
        # print('retry', count)

    for i, new_id in zip(trios, new_ids):
        codon[i]['id'] = new_id


def deform_nucleotide(seq):
    seq = [*seq]
    indices = [i for i in range(0, len(seq)) if seq[i] in 'ATCGUNatcgun']
    assert indices
    for i in random.sample(indices, min(3, len(indices))):
        match seq[i]:
            case 'A':
                seq[i] = random.choice('TCGUN')
            case 'T':
                seq[i] = random.choice('ACGUN')
            case 'C':
                seq[i] = random.choice('ATGUN')
            case 'G':
                seq[i] = random.choice('ATCUN')
            case 'U':
                seq[i] = random.choice('ATCGN')
            case 'N':
                seq[i] = random.choice('ATCGU')
            case 'a':
                seq[i] = random.choice('tcgun')
            case 't':
                seq[i] = random.choice('acgun')
            case 'c':
                seq[i] = random.choice('atgun')
            case 'g':
                seq[i] = random.choice('atcun')
            case 'u':
                seq[i] = random.choice('atcgn')
            case 'n':
                seq[i] = random.choice('atcgu')
    return ''.join(seq)


def deform_amino_acid(seq):
    seq = [*seq]
    indices = [i for i in range(0, len(seq)) if seq[i].isalpha() and seq[i].isascii()]
    assert indices
    for i in random.sample(indices, 3):
        if seq[i].isupper():
            chrs = [chr(i) for i in range(ord('A'), ord('Z') + 1)]
        else:
            chrs = [chr(i) for i in range(ord('a'), ord('z') + 1)]
        chrs.remove(seq[i])
        seq[i] = random.choice(chrs)
    return ''.join(seq)


def generate_solutions():
    BatchAhocorasickTagger.use_table_style = False
    for pn, lang, text, rowspan, colspan, align, valign, style, thead, codon, training in generate_table():
        tagger = BatchAhocorasickTagger(text, rowspan, colspan, align, valign, style, thead, codon)
        text = tagger.htmlContent
        codon = [tagger.extract(Object(codon), False) for codon in tagger.codon]
        if not codon:
            continue

        for obj in codon:
            if obj['type'] != 'nucleotide':
                obj['type'] = 'amino acid'

        good_answer = '\n'.join(std.json_encode(obj) for obj in codon)
        codon_with_id = [obj for obj in codon if 'id' in obj]
        if len(codon_with_id) > 1:
            deform_id(codon_with_id)
        else:
            for obj in codon:
                if obj['type'] == 'nucleotide':
                    obj['seq'] = deform_nucleotide(obj['seq'])
                else:
                    obj['seq'] = deform_amino_acid(obj['seq'])

        bad_answer = '\n'.join(std.json_encode(obj) for obj in codon)
        assert good_answer != bad_answer
        yield pn, text, good_answer, bad_answer


def generate_prompt(pn, text, good_answer, bad_answer):
    prompt = f'''\
```html
{text}
```
The HTML document above is a table of biological sequences with SEQ ID NO.
Please extract the nucleotide/amino acid sequences and their SEQ ID NO (if any) from the table and give me the jsonl output.'''

    return {
        'id': 0,
        'lang': 'en',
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
            f'codon:{pn}',
            'codon:badcase'
        ], 
        'training': 62,
    }


def generate_reward_data():
    count = 0
    for pn, text, good_answer, bad_answer in generate_solutions():
        yield generate_prompt(pn, text, good_answer, bad_answer)
        count += 1
    print(f'in {__file__}, count(data) = {count}')


if __name__ == '__main__':
    from models.corpus.synthetic import load_data
    load_data([*generate_reward_data()], __file__)
