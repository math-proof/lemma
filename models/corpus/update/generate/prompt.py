from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/generate/prompt &
sync_playwright("http://localhost/label/query.php?kwargs[repeat]=submit&kwargs[set][training]=20&kwargs[prompt]=summary-gpt-1.1&from[corpus]=reward&where[and][0][regexp][0]=text&where[and][0][regexp][1]=%E3%80%90%E8%BE%93%E5%85%A5%EF%BC%9A&where[and][1][eq][0]=training&where[and][1][eq][1]=63&limit=1")
