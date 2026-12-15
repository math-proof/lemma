import Lemma.Tensor.GtLength.of.GtLength_0
import Lemma.Tensor.Sum_0.eq.Sum_Get
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Sum_0.as.Sum_Get.of.GtLength_0)
- [fin](?lemma=Tensor.Sum_0.as.Sum_Get.of.GtLength_0.fin)
- [cast](?lemma=Tensor.Sum_0.eq.Cast_Sum_Get.of.GtLength_0)
- [cast.fin](?lemma=Tensor.Sum_0.eq.Cast_Sum_Get.of.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [AddCommMonoid α]
-- given
  (h : s.length > 0)
  (X : Tensor α s) :
-- imply
  X.sum 0 ≃ ∑ i : Fin s[0], X[i]'(GtLength.of.GtLength_0 h X i) := by
-- proof
  match s with
  | [] =>
    contradiction
  | s₀ :: s =>
    rw [Sum_0.eq.Sum_Get]
    rfl

@[path]
private lemma ndarray
  [AddCommMonoid α]
-- given
  (h : s.length > 0)
  (X : NDArray α s) :
-- imply
  SEq (Vector := fun k => NDArray α k) (X.sum 0)
    (∑ i : Fin s[0], X[i]'(GtLength.of.GtLength_0.ndarray h X i)) := by
-- proof
  match s with
  | [] =>
    simp at h
  | s₀ :: s =>
    rw [Sum_0.eq.Sum_Get.ndarray]
    rfl


-- created on 2025-11-06
-- updated on 2026-12-15
