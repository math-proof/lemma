from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/sentiment/correct &
sync_playwright(
    "http://localhost/label/query.php?from[corpus]=sentiment&where[eq][0]=training&where[eq][1]=1&limit=1&kwargs[torch]=Nemotron&kwargs[model]=patent-webgpt&limit=1&where[eq][0]=training&where[eq][1]=1&limit=1&kwargs[repeat]=submit"
)
