import Lemma.Tensor.Softmax.as.Stack_Softmax.of.Eq.GtLength
open Tensor Nat


/--
attribute generated:
- [path](?lemma=Tensor.Softmax.as.Stack_Softmax.of.LtAdd_1Length)
- [cast](?lemma=Tensor.Softmax.eq.Cast_Stack_Softmax.of.LtAdd_1Length)
-/
@[path, cast]
private lemma main
  [Exp α]
  {d : ℕ}
-- given
  (h : d + 1 < s.length)
  (X : Tensor α s) :
-- imply
  have h_length : s.length > 0 := by linarith
  have := Length.eq.Get_0.of.GtLength_0 h_length X
  X.softmax (d + 1) ≃ [i < s[0]] (X[i].softmax d) := by
-- proof
  match s with
  | [] =>
    contradiction
  | s₀ :: s =>
    apply Softmax.as.Stack_Softmax.of.Eq.GtLength rfl
    apply Lt_Sub.of.LtAdd h

@[path, cast]
private lemma ndarray
  [Exp α]
  {d : ℕ}
-- given
  (h : d + 1 < s.length)
  (X : NDArray α s) :
-- imply
  have h_length : s.length > 0 := by linarith
  have := Length.eq.Get_0.of.GtLength_0.ndarray h_length X
  X.softmax (d + 1) ≃ [i : s[0]] (X[i].softmax d) := by
-- proof
  match s with
  | [] =>
    contradiction
  | s₀ :: s =>
    apply Softmax.as.Stack_Softmax.of.Eq.GtLength.ndarray rfl
    apply Lt_Sub.of.LtAdd h


-- created on 2025-11-30
-- updated on 2026-12-30
