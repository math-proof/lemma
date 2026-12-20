from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/sentiment/detect &
sync_playwright(
    "http://localhost/label/query.php?kwargs[repeat]=submit&kwargs[torch]=Nemotron&kwargs[set][label][0]=null&kwargs[set][label][1]=error&kwargs[sleep]=0&from[corpus]=reward&where[and][0][eq][0]=training&where[and][0][eq][1]=62&where[and][1][regexp][0]=source&where[and][1][regexp][1]=sentiment_analysis&where[and][2][is][0][json_extract][0]=label&where[and][2][is][0][json_extract][1]=%24%5B2%5D&where[and][2][is][1]=NULL&limit=100"
)