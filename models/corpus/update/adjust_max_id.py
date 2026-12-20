import os
os.environ['MYSQL_DATABASE'] = 'corpus'
from patch import MySQL

def adjust_max_id(table='dialog'):
    while True:
        [[hole]] = MySQL.instance.query(f'select id from `{table}` where id + 1 not in (select id from `{table}`) limit 1')
        [[max_id]] = MySQL.instance.query(f'select max(id) from `{table}`')
        if hole == max_id:
            rows = list(MySQL.instance.query(f'select id from `{table}` where id + 1 not in (select id from `{table}`) limit 2'))
            if len(rows) < 2:
                break
            [[first], [second]] = rows
            hole = min(first, second)
        assert hole < max_id
        sql = f'update `{table}` set id = {hole + 1} where id = {max_id}'
        print('sql =', sql)
        rowcount = MySQL.instance.execute(sql)
        print('rowcount =', rowcount)

    [[max_id]] = MySQL.instance.query(f'select max(id) from `{table}`')
    rowcount = MySQL.instance.execute(f'alter table `{table}` auto_increment = {max_id + 1}')
    print('rowcount =', rowcount)

if __name__ == '__main__':
    # bash run.sh models.corpus.update.adjust_max_id
    adjust_max_id()

