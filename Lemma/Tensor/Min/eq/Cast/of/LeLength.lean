import Def.Tensor.Tensor_EraseIdx.Nat
import Instance.Data.Tensor.Tensor
import Def.Tensor.TensorFin_EraseIdx.FinLength.Function_Function_Prop
import Instance.Data.Vector.Functions
open List


@[path]
private lemma main
  [NeZero s.prod]
  [LT α] [DecidableLT α]
-- given
  (h : s.length ≤ d)
  (X : Tensor α s) :
-- imply
  X.min d = cast (congrArg (Tensor α) (EqEraseIdx.of.LeLength h).symm) X := by
-- proof
  unfold Tensor.min Tensor.aminmax
  split_ifs with h_0
  ·
    omega
  ·
    rfl

@[path]
private lemma ndarray
  [NeZero s.prod]
  [LT α] [DecidableLT α]
-- given
  (h : s.length ≤ d)
  (X : NDArray α s) :
-- imply
  X.min d = cast (congrArg (NDArray α) (EqEraseIdx.of.LeLength h).symm) X := by
-- proof
  unfold NDArray.min NDArray.aminmax
  split_ifs with h_0
  ·
    omega
  ·
    rfl


-- created on 2025-12-04
-- updated on 2026-12-11
