from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/source/answer_breadth &
# tail -100f ../logs/answer_breadth.log
sql = '''
select * from corpus.reward where training = 20 and source not regexp 'answer_breadth' and source regexp 'techSeek' limit 100
'''
sync_playwright(
    "http://localhost/label/query.php?kwargs[source][label]=http://192.168.18.102:5000/answer_breadth&kwargs[repeat]=submit&kwargs[sleep]=0", 
    sql=sql
)
