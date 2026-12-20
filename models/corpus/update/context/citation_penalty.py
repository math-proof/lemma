from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/context/citation_penalty --log context_citation_penalty &
# tail -100f ../logs/context_citation_penalty.log
sql = '''
select 
    * 
from 
    corpus.reward 
where 
    training = 22 and 
    context regexp '"thought"' and 
    not json_contains_path(context, 'one', '$."thought.citation_penalty"') 
    and json_length(answer) > 0
limit 1
'''

# sync_playwright(
    # "http://localhost/label/query.php?kwargs[context][thought][context.database]=http://192.168.18.102:5001/citation_penalty&kwargs[repeat]=submit&kwargs[sleep]=0", 
    # sql=sql
# )