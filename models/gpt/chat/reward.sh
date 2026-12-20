# bash models/gpt/chat/reward.sh
# export PYDEVD_HOST=192.168.16.92
export CUDA_VISIBLE_DEVICES=0,1,2,3,4,5,6,7
export CUDA_VISIBLE_DEVICES=0,1,2,3
# this might cause error due to insufficient cpu memory: `stributed.elastic.multiprocessing.api: [WARNING] Sending process 1937 closing signal SIGTERM`
# export DEBUG_COMPARE=1 
# export NVTE_FLASH_ATTN=1
# MODEL_NAME=Skywork/Llama-3.1-8B-v0.2
# MODEL_NAME=Nemotron/Llama-3.1-70B-LoRA
# MODEL_NAME=Skywork/Llama-3.1-8B-v0.2
MODEL_NAME=RLHFlow/Llama3-8B-v0.6

task=chat 
algorithm=reward
mode=eval
bash run.sh models.gpt.$task.$algorithm.instance.$mode $MODEL_NAME/$algorithm \
  --tp 4 \
  --pp 1 \
  --ep 1 \
  --lr 0 \
  --jsonl data/$task/$algorithm-$mode.jsonl \
  --model-max-length 8192 \
  --num-microbatches 8 \
  --use-legacy-models false \
  --zero-stage null \
  --gradient-checkpointing \
  --patience NaN \
  --device-map null \
  --reload &
  # --lora-rank 8 \