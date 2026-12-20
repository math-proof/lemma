# from models.corpus.playwright import sync_playwright
# ps aux | grep run.py | grep -v grep | grep -v train
sql = '''
select * from corpus.reward where training = 22 and json_length(answer) = 0 and lang in ('cn', 'en') and context like 'null' order by id desc limit 1
'''
# sync_playwright(
    # "http://localhost/label/query.php?kwargs[repeat]=submit&kwargs[num_return_sequences]=0&kwargs[sleep]=30&kwargs[answer][-1]=techSeek", 
    # sql=sql
# )



if __name__ == '__main__':
    ...
