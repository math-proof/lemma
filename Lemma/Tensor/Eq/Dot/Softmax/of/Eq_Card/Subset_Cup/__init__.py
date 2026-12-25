from . import gather
from . import Eq_Clip

# The clipped gather proofs still use the original dotted attribute path.
def __getattr__(name):
    if name != 'position_representation':
        raise AttributeError(name)
    from types import SimpleNamespace
    from Lemma.Matrix.XEqGetSDotGetSoftmax_Slice_Add.NDArrayReal import Injective
    return SimpleNamespace(relative=SimpleNamespace(gather=Injective))
