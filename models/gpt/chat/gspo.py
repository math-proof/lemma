from models.gpt.chat import ChatRLHF
from patch.rlhf.grpo import GRPOEngine


# [Group Sequence Policy Optimization](https://arxiv.org/abs/2507.18071)
# [PAI-ChatLearn](https://mp.weixin.qq.com/s/ODl1_yZk-cJdBdE7TwLAZA)
class GSPOEngine(ChatRLHF, GRPOEngine):
    clip_ratio_low = GRPOEngine.clip_ratio_low / 200
    clip_ratio_high = GRPOEngine.clip_ratio_high / 200
    importance_sampling = 'sequence' # sequence-level importance sampling ratio
    '''
https://github.com/alibaba/Pai-Megatron-Patch/blob/main/examples/qwen3/run_mcore_qwen3_8b_grpo.sh
```bash
image_tag=dsw-registry.cn-shanghai.cr.aliyuncs.com/pai-training-algorithm/chatlearn:torch2.6.0-vllm0.8.5-ubuntu24.04-cuda12.6-py312
docker pull $image_tag
docker create --gpus all --net=host --shm-size="10g" --cap-add=SYS_ADMIN -v /data:/data --name chatlearn $image_tag sleep infinity
docker start chatlearn
docker exec -it chatlearn bash

git clone https://github.com/alibaba/ChatLearn.git
wget https://pai-vision-data-hz.oss-cn-zhangjiakou.aliyuncs.com/csrc/Pai-Megatron-Patch.tar
tar -xvf Pai-Megatron-Patch.tar

cd ChatLearn
CHATLEARN_ROOT=$(pwd)
MATH_lighteval=/data/$(whoami)/gitlab/assets/data/chat/MATH-lighteval
modelscope download --dataset AI-ModelScope/MATH-lighteval --local_dir $MATH_lighteval
python chatlearn/data/data_preprocess/math_lighteval.py --input_dir $MATH_lighteval --local_dir $MATH_lighteval
modelscope download --model Qwen/Qwen3-0.6B --local_dir /data/$(whoami)/gitlab/assets/Qwen/Qwen3-0.6B

cd ../Pai-Megatron-Patch/toolkits/distributed_checkpoints_convertor
pip install accelerate==1.8.1
bash scripts/qwen3/run_8xH20.sh \
    0.6B \
    /data/$(whoami)/gitlab/assets/Qwen/Qwen3-0.6B \
    /data/$(whoami)/gitlab/assets/Qwen/mcore/Qwen3-0.6B-to-mcore \
    false \
    true \
    bf16

cd ${CHATLEARN_ROOT}
cd ../Pai-Megatron-Patch/examples/qwen3
cp run_mcore_qwen3_8b_grpo.sh run_mcore_qwen3_0.6b_grpo.sh
# make some adjustment
vim run_mcore_qwen3_0.6b_grpo.sh
bash run_mcore_qwen3_0.6b_grpo.sh

RAY_prestart_worker_first_driver=0 ray start --head --port=30000 --node-ip-address=localhost --node-manager-port 30001 --node-name=localhost --system-config='{"object_timeout_milliseconds": 30000}' --dashboard-host=0.0.0.0 --dashboard-port=8265
```
'''


instance = GSPOEngine.instance

if __name__ == '__main__':
    task = 'chat'
