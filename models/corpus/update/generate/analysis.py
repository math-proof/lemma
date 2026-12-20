from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/generate/analysis &
# tail -100f ../logs/analysis.log
sql = r"""
select 
  *
from 
  corpus.reward 
where 
  training = 2 and 
    lang in ('en', 'cn') and 
    json_length(answer) = 2
limit 1
"""

sync_playwright(
    "http://localhost/label/query.php?kwargs[repeat]=submit&kwargs[sleep]=0&kwargs[set][0][training]=1&kwargs[set][1][training]=63&kwargs[analysis]=deepseek-v3",
    sql=sql
)
