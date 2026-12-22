import Lemma.Tensor.GtLength.of.GtLength_0
import Lemma.Tensor.Sum_0.eq.Sum_Stack_Get
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Sum_0.as.SumStack_Get.of.GtLength_0)
- [fin](?lemma=Tensor.Sum_0.as.SumStack_Get.of.GtLength_0.fin)
- [cast](?lemma=Tensor.Sum_0.eq.Cast_SumStack_Get.of.GtLength_0)
- [cast.fin](?lemma=Tensor.Sum_0.eq.Cast_SumStack_Get.of.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [Add α] [Zero α]
-- given
  (h : s.length > 0)
  (X : Tensor α s) :
-- imply
  X.sum 0 ≃ ∑ i < s[0], X[i]'(GtLength.of.GtLength_0 h X i) := by
-- proof
  match s with
  | [] =>
    contradiction
  | s₀ :: s =>
    rw [Sum_0.eq.Sum_Stack_Get]
    rfl

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (h : s.length > 0)
  (X : NDArray α s) :
-- imply
  X.sum 0 ≃ ([i : s[0]] X[i]'(GtLength.of.GtLength_0.ndarray h X i)).sum 0 := by
-- proof
  match s with
  | [] =>
    contradiction
  | s₀ :: s =>
    rw [Sum_0.eq.Sum_Stack_Get.ndarray]
    rfl


-- created on 2026-07-21
-- updated on 2026-12-22
