from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/label &
# tail -100f ../logs/label.log
sql = '''
select * from corpus.reward where training = 20 and label->'$[2]' is NULL and lang in ('cn', 'en') limit 100
'''
sync_playwright(
    "http://localhost/label/query.php?kwargs[label][2]=deepseek-v3&kwargs[repeat]=submit&kwargs[sleep]=0", 
    sql=sql
)
