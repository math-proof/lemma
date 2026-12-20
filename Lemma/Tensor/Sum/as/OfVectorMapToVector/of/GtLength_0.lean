import Lemma.Tensor.Sum.eq.OfVectorMapToVector
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Sum.as.OfVectorMapToVector.of.GtLength_0)
- [cast](?lemma=Tensor.Sum.eq.Cast_OfVectorMapToVector.of.GtLength_0)
-/
@[path, cast]
private lemma main
  [Add α] [Zero α]
-- given
  (h_s : s.length > 0)
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  X.sum (d + 1) ≃ Tensor.OfVector (X.toVector.map (·.sum d)) := by
-- proof
  match s with
  | .nil =>
    simp at h_s
  | s₀ :: s =>
    rw [Sum.eq.OfVectorMapToVector]
    rfl

@[path, cast]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (h_s : s.length > 0)
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  X.sum (d + 1) ≃ NDArray.OfVector (fun j => (X.toVector j).sum d) := by
-- proof
  match s with
  | .nil =>
    simp at h_s
  | s₀ :: s =>
    rw [Sum.eq.OfVectorMapToVector.ndarray]
    rfl


-- created on 2026-07-22
-- updated on 2026-12-20
