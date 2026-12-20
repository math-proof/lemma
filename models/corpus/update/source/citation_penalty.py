from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/source/citation_penalty &
# tail -100f ../logs/citation_penalty.log
sql = '''
select * from corpus.reward where training = 20 and source not regexp 'citation_penalty' and json_length(answer) > 1 limit 100
'''

sql = '''
with _t as (
    SELECT
        id,
        JSON_EXTRACT(source, '$[*].citation_penalty.score') as citation_penalty,
        json_length(source) as json_length_source
    FROM
        corpus.reward
    WHERE
        training = 22 AND JSON_LENGTH(answer) > 0
    having citation_penalty is null or json_length(citation_penalty) < json_length_source
)    
select
    *
from
    corpus.reward
    join _t using (id)
limit 1
'''

# sync_playwright(
#     "http://localhost/label/query.php?kwargs[source][context.database]=http://192.168.18.102:5001/citation_penalty&kwargs[repeat]=submit&kwargs[sleep]=0", 
#     sql=sql
# )

