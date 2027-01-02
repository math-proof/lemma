import Instance.Data.Tensor.Tensor
import Lemma.Nat.NotLt.is.Ge
import Lemma.List.Lt_LengthInsertIdxEraseIdx.GtLength
import Lemma.List.EqEraseIdx.LeLength
import Def.Tensor_EraseIdx.Tensor
open List


/--
attribute generated:
- [path](?lemma=Tensor.EqKeepdimCast.of.LeLength)
- [comm](?lemma=Tensor.Eq_KeepdimCast.of.LeLength)
-/
@[path, comm]
private lemma main
  {d : ℕ}
-- given
  (h : s.length ≤ d)
  (X : Tensor α s) :
-- imply
  (cast (congrArg (Tensor α) (EqEraseIdx.of.LeLength h).symm) X).keepdim = X := by
-- proof
  simp_all [Tensor.keepdim]

@[path, comm]
private lemma ndarray
  {d : ℕ}
-- given
  (h : s.length ≤ d)
  (X : NDArray α s) :
-- imply
  (cast (congrArg (NDArray α) (EqEraseIdx.of.LeLength h).symm) X).keepdim = X := by
-- proof
  simp_all [NDArray.keepdim]


-- created on 2025-11-28
-- updated on 2026-12-29
