from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/source/answer_depth &
# tail -100f ../logs/answer_depth.log
sql = '''
select * from corpus.reward where training = 20 and source not regexp 'answer_depth' and source regexp 'techSeek' limit 100
'''
sync_playwright(
    "http://localhost/label/query.php?kwargs[source]=http://192.168.18.102:5000/answer_depth&kwargs[repeat]=submit&kwargs[sleep]=0", 
    sql=sql
)

# http://localhost/label/query.php?kwargs[source]=http://192.168.18.102:5000/answer_depth&kwargs[repeat]=submit&kwargs[sleep]=0&sql=select%20*%20from%20corpus.reward%20where%20training%20=%2020%20and%20source%20not%20regexp%20%27answer_depth%27%20and%20source%20regexp%20%27techSeek%27%20limit%20100
