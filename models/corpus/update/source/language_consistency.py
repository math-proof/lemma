# from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/source/language_consistency &
# tail -100f ../logs/language_consistency.log
sql = '''
with _t as (
    SELECT
        id,
        JSON_EXTRACT(source, '$[*].language_consistency.score') as language_consistency,
        json_length(source) as json_length_source
    FROM
        corpus.reward
    WHERE
        training = 22 AND JSON_LENGTH(answer) > 0
    having language_consistency is null or json_length(language_consistency) < json_length_source
)
select
    *
from
    corpus.reward
    join _t using (id)
limit 1
'''
# sync_playwright(
    # "http://localhost/label/query.php?kwargs[source][lang]=http://192.168.18.102:5001/language_consistency&kwargs[repeat]=submit&kwargs[sleep]=0", 
    # sql=sql
# )

