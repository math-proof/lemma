# usage:
# bash models/gpt/completion/dpo.sh
# export PYDEVD_HOST=172.16.11.64
export CUDA_VISIBLE_DEVICES=0,1,2,3
task=completion
algorithm=dpo
# MODEL_NAME=uer/gpt2-chinese-cluecorpussmall
MODEL_NAME=meta-llama/llama3-1b
# MODEL_NAME=mistralai/Mistral-1B
# MODEL_NAME=mistralai/Mixtral-8x0.5B
# MODEL_NAME=Qwen/Qwen1.5-1B
# MODEL_NAME=Qwen/Qwen1.5-MoE-1B
# MODEL_NAME=deepseek-ai/DeepSeek-V2-1B
mode=train
bash run.sh models.gpt.$task.$algorithm.instance.$mode $MODEL_NAME/rlhf \
  --jsonl data/$task/rlhf.jsonl \
  --rules patch.cpp.repetition_penalty patch.nlp.lang.language_consistency \
  --reward null \
  --num-return-sequences 4 4 \
  --batch-size 2 \
  --model-max-length 128 \
  --num-microbatches 8 \
  --generation-epochs 2 \
  --reload true \
  --epochs 1000 \
  --lr 1e-5 \
  --pruning 0.01 \
  --tp 4 \
  --pp 1 \
  --ep 1 \
  --use-legacy-models false \
  --zero-stage null \
  --gradient-checkpointing &