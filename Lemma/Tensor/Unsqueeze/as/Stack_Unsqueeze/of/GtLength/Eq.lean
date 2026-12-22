import Lemma.Tensor.Unsqueeze.eq.Stack_Unsqueeze
import Lemma.Tensor.SEqStackS_UFnGet.of.Eq
open Tensor


@[path]
private lemma main
-- given
  (h : n = m)
  (X : Tensor α (n :: s))
  (d : ℕ) :
-- imply
  have : X.length = m := by aesop
  X.unsqueeze (d + 1) ≃ [i < m] (X[i].unsqueeze d) := by
-- proof
  rw [Unsqueeze.eq.Stack_Unsqueeze]
  apply SEqStackS_UFnGet.of.Eq h (·.unsqueeze d)

@[path]
private lemma ndarray
-- given
  (h : n = m)
  (X : NDArray α (n :: s))
  (d : ℕ) :
-- imply
  have : X.length = m := by aesop
  X.unsqueeze (d + 1) ≃ [i : m] (X[i].unsqueeze d) := by
-- proof
  rw [Unsqueeze.eq.Stack_Unsqueeze.ndarray]
  apply SEqStackS_UFnGet.of.Eq.ndarray h (·.unsqueeze d)


-- created on 2025-07-13
-- updated on 2026-12-22
