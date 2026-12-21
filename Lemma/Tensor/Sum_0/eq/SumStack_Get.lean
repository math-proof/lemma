import Lemma.Tensor.EqStack_Get
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Sum_0.eq.SumStack_Get)
- [fin](?lemma=Tensor.Sum_0.eq.SumStack_Get.fin)
-/
@[path, fin]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α (n :: s)) :
-- imply
  X.sum 0 = ∑ i < n, X[i] := by
-- proof
  conv_lhs => rw [← EqStack_Get X]
  rfl

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (X : NDArray α (n :: s)) :
-- imply
  X.sum 0 = ([i : n] X[i]).sum 0 := by
-- proof
  conv_lhs => rw [← EqStack_Get.ndarray X]
  rfl


-- created on 2026-07-22
-- updated on 2026-12-21
