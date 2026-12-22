import Lemma.Tensor.Sum.as.Stack_Sum.of.Eq
open Tensor Nat


/--
attribute generated:
- [path](?lemma=Tensor.Sum.as.Stack_Sum.of.GtLength)
- [cast](?lemma=Tensor.Sum.eq.Cast_Stack_Sum.of.GtLength)
-/
@[path, cast]
private lemma main
  [Add α] [Zero α]
  {d : ℕ}
-- given
  (h : d < s.length)
  (X : Tensor α s) :
-- imply
  have h_length : s.length > 0 := by linarith
  have := Length.eq.Get_0.of.GtLength_0 h_length X
  X.sum (d + 1) ≃ [i < s[0]] (X[i].sum d) := by
-- proof
  match s with
  | [] =>
    simp at h
  | s₀ :: s =>
    apply Sum.as.Stack_Sum.of.Eq rfl

@[path, cast]
private lemma ndarray
  [Add α] [Zero α]
  {d : ℕ}
-- given
  (h : d < s.length)
  (X : NDArray α s) :
-- imply
  have h_length : s.length > 0 := by linarith
  have := Length.eq.Get_0.of.GtLength_0.ndarray h_length X
  X.sum (d + 1) ≃ [i : s[0]] (X[i].sum d) := by
-- proof
  match s with
  | [] =>
    simp at h
  | s₀ :: s =>
    apply Sum.as.Stack_Sum.of.Eq.ndarray rfl


-- created on 2025-06-27
-- updated on 2026-12-22
