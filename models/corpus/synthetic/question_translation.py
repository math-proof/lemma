import random, std, regex as re


def generate_solutions():
    from patch import MySQL
    sql = '''select * from corpus.reward where label regexp 'task' and source regexp '"translation".*"pharm-0.9"' order by rand() limit 10000'''
    print(sql)
    yield from MySQL.instance.query(sql, dictionary=True)

def generate_reward_data():
    count = 0
    for obj in generate_solutions():
        yield obj
        count += 1
    print(f'in {__file__}, count(data) = {count}')


if __name__ == '__main__':
    from models.corpus.synthetic import load_data
    load_data([*generate_reward_data()], __file__)
