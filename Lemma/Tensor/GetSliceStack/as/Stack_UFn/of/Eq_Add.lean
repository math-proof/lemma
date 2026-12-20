import Lemma.Tensor.GetSliceStack.as.Stack_UFn
open Tensor


@[path]
private lemma main
  {n k j : ℕ}
-- given
  (h : n = k + j)
  (f : ℕ → Tensor α s) :
-- imply
  ([i < n] f i)[:k] ≃ [i < k] f i := by
-- proof
  rw [h]
  apply GetSliceStack.as.Stack_UFn

@[path]
private lemma ndarray
  {n k j : ℕ}
-- given
  (h : n = k + j)
  (f : ℕ → NDArray α s) :
-- imply
  ([i : n] f i)[:k] ≃ [i : k] f i := by
-- proof
  rw [h]
  apply GetSliceStack.as.Stack_UFn.ndarray


-- created on 2026-08-19
-- updated on 2026-12-20
