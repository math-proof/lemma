# export PYDEVD_HOST=192.168.16.92
# export CUDA_VISIBLE_DEVICES=0,1

if [ -z "$MODEL_NAME" ]; then
# MODEL_NAME=Nemotron/Llama-3.1-70B
# MODEL_NAME=Skywork/Llama-3.1-8B-v0.2
  MODEL_NAME=RLHFlow/Llama3-8B-v0.5
fi

# export NVTE_FLASH_ATTN=1
if [ -z "$CUDA_VISIBLE_DEVICES" ]; then
  # export CUDA_VISIBLE_DEVICES=0,1,2,3
  export CUDA_VISIBLE_DEVICES=0,1,2,3,4,5,6,7
fi

task=chat 
algorithm=reward
mode=eval
declare -A accuracy

if [ -z "$NPROC_PER_NODE" ]; then
  NPROC_PER_NODE=$(echo $CUDA_VISIBLE_DEVICES | awk -F ',' '{print NF}')
fi

jsonl_files=(
  ../assets/data/test/*.jsonl
  ../assets/data/chat/reward-eval.jsonl
)

for jsonl in "${jsonl_files[@]}"; do
  echo "start evaluating $jsonl:"
  bash run.sh models.gpt.$task.$algorithm.instance.$mode $MODEL_NAME/$algorithm \
    --jsonl $jsonl \
    --model-max-length 8192 \
    --num-microbatches 8 \
    --reload \
    --tp $NPROC_PER_NODE \
    --pp 1 \
    --ep 1 \
    --use-legacy-models false
  
  jsonl=$(basename $jsonl)
  accuracy["${jsonl%%.*}"]=$(grep -oP "(?<='accuracy': )\d+\.\d+" ../logs/eval.log)
  echo "finish evaluating $jsonl"
done

max_len=0
for key in "${!accuracy[@]}"; do
    current_len=${#key}
    if (( current_len > max_len )); then
        max_len=$current_len
    fi
done

printf -v dashes '%*s' "$max_len"
dashes=${dashes// /-}

printf "| %-${max_len}s | %-8s |\n" "Task" "accuracy"
echo "| $dashes | -------- |"

for key in "${!accuracy[@]}"; do
    value="${accuracy[$key]}"
    printf "| %-${max_len}s | %-8.3f |\n" "$key" "$value"
done