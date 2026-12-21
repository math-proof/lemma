import Lemma.Tensor.SEqStackS_UFnGet.of.Eq
import Lemma.Tensor.Sum.eq.Stack_Sum
open Tensor


@[path]
private lemma main
  [Add α] [Zero α]
-- given
  (h : n = m)
  (X : Tensor α (n :: s))
  (d : ℕ) :
-- imply
  have : X.length = m := by aesop
  X.sum (d + 1) ≃ [i < m] (X[i].sum d) := by
-- proof
  rw [Sum.eq.Stack_Sum]
  apply SEqStackS_UFnGet.of.Eq (g := (·.eraseIdx d)) h (·.sum d)

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (h : n = m)
  (X : NDArray α (n :: s))
  (d : ℕ) :
-- imply
  have : X.length = m := by aesop
  X.sum (d + 1) ≃ [i : m] (X[i].sum d) := by
-- proof
  rw [Sum.eq.Stack_Sum.ndarray]
  apply SEqStackS_UFnGet.of.Eq.ndarray (g := (·.eraseIdx d)) h (·.sum d)


-- created on 2025-06-27
-- updated on 2026-12-21
