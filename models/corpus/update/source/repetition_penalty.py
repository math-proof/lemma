from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/source/repetition_penalty &
# tail -100f ../logs/repetition_penalty.log
sql = '''
with _t as (
    select
        id,
        sum(jt.source -> '$.repetition_penalty.score' is null) as null_count
    from
        corpus.reward
        cross join json_table(
            source,
            '$[*]' COLUMNS (source JSON PATH '$')
        ) AS jt
    where
        training = 20 and JSON_LENGTH(answer) > 0
    group by
        id
    having
        null_count > 0
)
select
    *
from
    corpus.reward
    join _t using (id)
limit 100
'''
# the above select statement is too slow to execute, so we need to optimize it
sql = '''
with _t as (
    SELECT
        id,
        JSON_EXTRACT(source, '$[*].repetition_penalty.score') as repetition_penalty,
        json_length(source) as json_length_source
    FROM
        corpus.reward
    WHERE
        training = 22 AND JSON_LENGTH(answer) > 0
    having repetition_penalty is null or json_length(repetition_penalty) < json_length_source
)
select
    *
from
    corpus.reward
    join _t using (id)
limit 1
'''


# sync_playwright(
#     "http://localhost/label/query.php?kwargs[source]=http://192.168.18.102:5001/repetition_penalty&kwargs[repeat]=submit&kwargs[sleep]=0", 
#     sql=sql
# )

# http://localhost/label/query.php?into[corpus]=reward&kwargs[source]=http://192.168.18.102:5001/repetition_penalty&text=?&kwargs[test]=1

