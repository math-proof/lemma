import Lemma.Tensor.Abs.eq.IteLe
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.ItemAbs.eq.AbsItem)
- [comm](?lemma=Tensor.AbsItem.eq.ItemAbs)
-/
@[path, comm]
private lemma main
  [AddGroup α] [LinearOrder α]
-- given
  (a : Tensor α []) :
-- imply
  |a|.item = |a.item| := by
-- proof
  rw [Abs.eq.IteLe, abs_eq_max_neg, max_def]
  split_ifs <;> simp [ItemNeg.eq.NegItem]

@[path, comm]
private lemma ndarray
  [AddGroup α] [LinearOrder α]
-- given
  (a : NDArray α []) :
-- imply
  |a|.item = |a.item| := by
-- proof
  rw [Abs.eq.IteLe.ndarray, abs_eq_max_neg, max_def]
  split_ifs <;> simp [ItemNeg.eq.NegItem.ndarray]


-- created on 2026-09-07
-- updated on 2026-12-15
