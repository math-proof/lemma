from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/source/Skywork_LoRA &
# tail -100f ../logs/Skywork_LoRA.log
sql = '''
with _t as (
    SELECT
        id,
        JSON_EXTRACT(source, '$[*]."Skywork/Llama-3.1-8B-v0.2-LoRA/reward"') as Skywork,
        json_length(source) as json_length_source
    FROM
        corpus.reward
    WHERE
        training = 20 AND JSON_LENGTH(answer) > 0
    having Skywork is null or json_length(Skywork) < json_length_source
)    
select
    *
from
    corpus.reward
    join _t using (id)
limit 100
'''
sync_playwright(
    "http://localhost/label/query.php?kwargs[source][text]=http://192.168.18.102:5000/Skywork/Llama-3.1-8B-v0.2-LoRA/reward&kwargs[repeat]=submit&kwargs[sleep]=0", 
    sql=sql
)
