from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/source/syntax_penalty &
# tail -100f ../logs/syntax_penalty.log

sql = '''
with _t as (
    SELECT
        id,
        JSON_EXTRACT(source, '$[*].syntax_penalty.score') as syntax_penalty,
        json_length(source) as json_length_source
    FROM
        corpus.reward
    WHERE
        training = 20 AND JSON_LENGTH(answer) > 0
    having syntax_penalty is null or json_length(syntax_penalty) < json_length_source
)    
select
    *
from
    corpus.reward
    join _t using (id)
limit 100
'''

sync_playwright(
    "http://localhost/label/query.php?kwargs[source][lang]=http://192.168.18.102:5000/syntax_penalty&kwargs[repeat]=submit&kwargs[sleep]=0", 
    sql=sql
)
