import Lemma.Tensor.PermuteHead.as.Rotate.of.LeLength
open Tensor


@[path]
private lemma main
  {s : List ℕ}
-- given
  (X : Tensor α s) :
-- imply
  X.permuteHead s.length ≃ X.rotate 1 := by
-- proof
  apply PermuteHead.as.Rotate.of.LeLength
  rfl

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (X : NDArray α s) :
-- imply
  X.permuteHead s.length ≃ X.rotate 1 := by
-- proof
  apply PermuteHead.as.Rotate.of.LeLength.ndarray
  rfl


-- created on 2025-10-18
-- updated on 2026-12-20
