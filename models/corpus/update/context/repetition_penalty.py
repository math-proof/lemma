# from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/context/repetition_penalty --log context_repetition_penalty &
# tail -100f ../logs/context_repetition_penalty.log
sql = '''
select 
    * 
from 
    corpus.reward 
where 
    training = 22 and 
    context regexp '"thought"' and 
    not json_contains_path(context, 'one', '$."thought.repetition_penalty"') 
    and json_length(answer) > 0
limit 1
'''

# sync_playwright(
#     "http://localhost/label/query.php?kwargs[context][thought]=http://192.168.18.102:5001/repetition_penalty&kwargs[repeat]=submit&kwargs[sleep]=0", 
#     sql=sql
# )

# select count(id) from corpus.reward where training = 20 and context->>'$."thought.repetition_penalty".score' < 0 limit 40
