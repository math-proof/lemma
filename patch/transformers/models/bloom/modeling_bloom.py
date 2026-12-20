from patch import Inject
from megatron.core import parallel_state
from megatron.core.tensor_parallel.layers import VocabParallelEmbedding
from megatron.legacy.model.fused_layer_norm import MixedFusedLayerNorm


# Add LayerNorm to VocabParallelEmbedding, which is used in Bloom Language Model.
@Inject
class VocabParallelEmbedding:
    def __init__(self, *args, **kwargs):
        VocabParallelEmbedding.__init__.__func__(self, *args, **kwargs)
        if parallel_state.is_pipeline_first_stage():
            self.norm = MixedFusedLayerNorm(self.embedding_dim)

    def forward(self, tensor):
        tensor = VocabParallelEmbedding.forward.__func__(self, tensor)
        if parallel_state.is_pipeline_first_stage():
            tensor = self.norm(tensor)
        return tensor
