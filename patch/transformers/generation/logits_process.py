import torch
from transformers.generation.logits_process import RepetitionPenaltyLogitsProcessor, MinLengthLogitsProcessor
from patch import Inject


@Inject
class RepetitionPenaltyLogitsProcessor:
    def __call__(self, input_ids: torch.LongTensor, scores: torch.FloatTensor) -> torch.FloatTensor:
        score = torch.gather(scores, 1, input_ids) # ie, torch.vstack([scores[i, input_ids[i]] for i in range(len(input_ids))])

        # if score < 0 then repetition penalty has to be multiplied to reduce the token probabilities
        score = torch.where(score < 0, score * self.penalty, score / self.penalty)
        return scores.scatter(1, input_ids, score)


@Inject
class MinLengthLogitsProcessor:
    def __call__(self, input_ids, logits):
        scores = MinLengthLogitsProcessor.__call__.__func__(self, input_ids, logits)
        assert self.pad_token_id is not None
        scores[:, self.pad_token_id] = -torch.inf
        cpu_data = logits.detach().cpu()
        logits.untyped_storage().resize_(0)
        logits.data = cpu_data
        return scores

