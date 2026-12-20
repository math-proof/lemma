import os
from models.gpt.chat import ChatRLHF
from patch.rlhf.grpo import GRPOEngine


class GRPOEngine(ChatRLHF, GRPOEngine):
    num_return_sequences = 4


instance = GRPOEngine.instance

if __name__ == '__main__': 
    os.environ["CUDA_VISIBLE_DEVICES"] = "0,1,2,3"
    task = 'chat'
    MODEL_NAME = 'LLM-Research/Llama-3.2-1B-Instruct'
    instance.eval(
        MODEL_NAME + '/grpo',
        jsonl=f"data/{task}/math",
        model_max_length=1024,
        batch_size=2,
        rules=["models.gpt.chat.synthetic.rl.value_verifier", "models.gpt.chat.synthetic.rl.answer_format", "patch.cpp.repetition_penalty", "patch.nlp.lang.language_consistency"],
        tp=4,
        num_microbatches=1,
        num_return_sequences=1,
        generation_epochs=1,
        prompt_epochs=32,
        pruning=0.01,
        training=0,
        reload=True,
        sort=True
    )

