import torch
from transformers.generation.stopping_criteria import MaxLengthCriteria
from patch import Inject

from . import push_next_tokens
from ...megatron import send_from_last_pipeline_stage, recv_from_last_pipeline_stage, ParallelState


@Inject
class MaxLengthCriteria:
    def __call__(self, input_ids, scores, **kwargs):
        if ParallelState.pipeline_model_parallel.next_rank:  # it isn't the last stage because it has a next rank 
            # receive the next_tokens from the last stage for synchronization.
            push_next_tokens(input_ids, recv_from_last_pipeline_stage((input_ids.shape[0], 1), input_ids.dtype))

        elif ParallelState.pipeline_model_parallel.rank:  # it must be the last stage and it isn't the first stage
            # send the next_tokens to all the previous stages so the next input to the network is correct.
            send_from_last_pipeline_stage(input_ids[:, -1:].contiguous())

        return MaxLengthCriteria.__call__.__func__(self, input_ids, scores, **kwargs)
