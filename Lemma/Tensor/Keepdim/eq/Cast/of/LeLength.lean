import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Instance.Data.Tensor.Tensor
import Lemma.Nat.NotLt.is.Ge
import Lemma.List.Lt_LengthInsertIdxEraseIdx.GtLength
import Lemma.List.EqEraseIdx.LeLength
import Def.Tensor_EraseIdx.Tensor
import Theorem.Data.Tensor.Functions


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h : s.length ≤ d)
  (X : Tensor α (s.eraseIdx d)) :
-- imply
  X.keepdim = cast (congrArg (Tensor α) (List.EqEraseIdx.of.LeLength h)) X := by
-- proof
  unfold Tensor.keepdim
  split_ifs with h_0
  .
    omega
  .
    rfl

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : s.length ≤ d)
  (X : NDArray α (s.eraseIdx d)) :
-- imply
  X.keepdim = cast (congrArg (NDArray α) (List.EqEraseIdx.of.LeLength h)) X := by
-- proof
  unfold NDArray.keepdim
  split_ifs with h_0
  .
    omega
  .
    rfl


-- created on 2025-12-04
-- updated on 2026-12-09
