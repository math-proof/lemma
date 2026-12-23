import Lemma.Tensor.SEqPermutePermute.of.Gt.GtLength
open Tensor


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h_i : s.length > i)
  (h : i > j)
  (X : Tensor α s) :
-- imply
  let d := i - j
  ∃ Y : Tensor α (s.permute ⟨i, by grind⟩ (-d)), Y.permute ⟨j, by simp; omega⟩ d ≃ X := by
-- proof
  intro d
  use X.permute ⟨i, by linarith⟩ (-d)
  apply SEqPermutePermute.of.Gt.GtLength h_i h

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h_i : s.length > i)
  (h : i > j)
  (X : NDArray α s) :
-- imply
  let d := i - j
  ∃ Y : NDArray α (s.permute ⟨i, by grind⟩ (-d)), Y.permute ⟨j, by simp; omega⟩ d ≃ X := by
-- proof
  intro d
  use X.permute ⟨i, by linarith⟩ (-d)
  apply SEqPermutePermute.of.Gt.GtLength.ndarray h_i h


-- created on 2025-10-25
-- updated on 2026-12-23
