from models.corpus.playwright import sync_playwright
# bash run.sh models/corpus/update/sift/Skywork_LoRA &
sync_playwright(
    "http://localhost/label/query.php?kwargs[repeat]=submit&kwargs[torch]=Skywork_LoRA&kwargs[sleep]=0&kwargs[set][training][0]=4&kwargs[set][training][1]=63&from[corpus]=reward&where[and][0][eq][0]=training&where[and][0][eq][1]=5&where[and][1][eq][0][json_length]=answer&where[and][1][eq][1]=2&where[and][2][regexp][0]=source&where[and][2][regexp][1]=%22seek&limit=100"
)