# bash run.sh models/corpus/delete/duplicates &
# bash run.sh models/corpus/delete/duplicates/having --training=2 --log duplicate_2 &
# tail -100f ../logs/duplicate_2.log
# http://localhost/label/query.php?from[information_schema]=PROCESSLIST&INFO=^select%20\*%20from%20corpus\.reward%20where%20find_in_set

def sync_playwright(sql):
    from models.corpus.playwright import sync_playwright
    sync_playwright(
        f"http://localhost/label/query.php?kwargs[repeat]=1&kwargs[sleep]=0&kwargs[delete]=duplicate",
        r'data\.length',
        sql=sql
    )

def having(training):
    sync_playwright(f'''\
select 
  * 
from 
  corpus.reward
where 
  find_in_set(
    id, 
    (
      select 
        group_concat(id)
      from 
        corpus.reward 
      group by 
        text 
      having 
        count(*) > 1 and 
          max(training) = {training}
      limit 1
    )
  ) 
order by 
  training asc 
limit 2''')


if __name__ == '__main__':
    sync_playwright(f'''\
select 
  * 
from 
  corpus.reward
where 
  find_in_set(
    id, 
    (
      select 
        group_concat(id)
      from 
        corpus.reward 
      group by 
        text 
      having 
        count(*) > 1
      limit 1
    )
  ) 
order by 
  training asc 
limit 2''')

# check duplicate data:
# http://localhost/label/query.php?select[0][group_concat]=id&select[1][group_concat]=training&from[corpus]=reward&group=text&having[gt][0][count]=*&having[gt][1]=1&limit=100000