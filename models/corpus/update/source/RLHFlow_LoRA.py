from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/source/RLHFlow_LoRA &
# tail -100f ../logs/RLHFlow_LoRA.log
sql = '''
with _t as (
    SELECT
        id,
        JSON_EXTRACT(source, '$[*]."RLHFlow/Llama3-8B-v0.1-LoRA/reward"') as RLHFlow,
        json_length(source) as json_length_source
    FROM
        corpus.reward
    WHERE
        training = 20 AND JSON_LENGTH(answer) > 0
    having RLHFlow is null or json_length(RLHFlow) < json_length_source
)    
select
    *
from
    corpus.reward
    join _t using (id)
limit 100
'''
sync_playwright(
    "http://localhost/label/query.php?kwargs[source][text]=http://192.168.18.102:5000/RLHFlow/Llama3-8B-v0.1-LoRA/reward&kwargs[repeat]=submit&kwargs[sleep]=0", 
    sql=sql
)
