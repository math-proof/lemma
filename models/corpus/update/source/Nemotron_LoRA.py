from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/source/Nemotron_LoRA &
# tail -100f ../logs/Nemotron_LoRA.log
sql = '''
with _t as (
    SELECT
        id,
        JSON_EXTRACT(source, '$[*]."Nemotron/Llama-3.1-70B-LoRA/reward"') as Nemotron,
        json_length(source) as json_length_source
    FROM
        corpus.reward
    WHERE
        training = 20 AND JSON_LENGTH(answer) > 0
    having Nemotron is null or json_length(Nemotron) < json_length_source
)    
select
    *
from
    corpus.reward
    join _t using (id)
limit 100
'''
sync_playwright(
    "http://localhost/label/query.php?kwargs[source][text]=http://localhost:5002/Nemotron/Llama-3.1-70B-LoRA/reward&kwargs[repeat]=submit&kwargs[sleep]=0", 
    sql=sql
)
