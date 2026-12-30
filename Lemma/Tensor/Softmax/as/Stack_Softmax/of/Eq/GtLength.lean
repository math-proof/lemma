import Lemma.Tensor.Softmax.eq.Stack_Softmax.of.GtLength
open Tensor


@[path]
private lemma main
  [Exp α]
  {d : ℕ}
-- given
  (h₀ : n = m)
  (h₁ : s.length > d)
  (X : Tensor α (n :: s)) :
-- imply
  have : X.length = m := by aesop
  X.softmax (d + 1) ≃ [i < m] (X[i].softmax d) := by
-- proof
  rw [Softmax.eq.Stack_Softmax.of.GtLength h₁]
  apply SEqStackS_UFnGet.of.Eq (g := id) h₀ (·.softmax d)

@[path]
private lemma ndarray
  [Exp α]
  {d : ℕ}
-- given
  (h₀ : n = m)
  (h₁ : s.length > d)
  (X : NDArray α (n :: s)) :
-- imply
  have : X.length = m := by aesop
  X.softmax (d + 1) ≃ [i : m] (X[i].softmax d) := by
-- proof
  rw [Softmax.eq.Stack_Softmax.of.GtLength.ndarray h₁]
  apply SEqStackS_UFnGet.of.Eq.ndarray (g := id) h₀ (·.softmax d)


-- created on 2025-11-30
-- updated on 2026-12-30
