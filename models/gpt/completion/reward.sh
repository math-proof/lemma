# export PYDEVD_HOST=172.16.11.153
export CUDA_VISIBLE_DEVICES=0,1,2,3
# export DEBUG_COMPARE=1
# export NVTE_FLASH_ATTN=1

task=completion
algorithm=reward
# MODEL_NAME=uer/gpt2-chinese-cluecorpussmall
# MODEL_NAME=meta-llama/llama3-1b
# MODEL_NAME=mistralai/Mistral-1B
# MODEL_NAME=mistralai/Mixtral-8x0.5B
# MODEL_NAME=Qwen/Qwen1.5-1B
# MODEL_NAME=Qwen/Qwen1.5-MoE-1B
MODEL_NAME=deepseek-ai/DeepSeek-V2-1B
mode=train
# mode=eval
bash run.sh models.gpt.$task.$algorithm.instance.$mode $MODEL_NAME/$algorithm \
  --jsonl data/$task/$algorithm.jsonl \
  --model-max-length 512 \
  --num-microbatches 8 \
  --reload \
  --epochs 1000 \
  --lr 1e-5 \
  --patience 3 \
  --tp 2 \
  --pp 1 \
  --ep 2 \
  --use-legacy-models \
  --zero-stage null \
  --gradient-checkpointing
