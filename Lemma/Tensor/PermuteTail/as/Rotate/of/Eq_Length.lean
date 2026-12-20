import Lemma.Tensor.PermuteTail.as.Rotate
open Tensor


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h : n = s.length)
  (X : Tensor α s) :
-- imply
  X.permuteTail n ≃ X.rotate (n - 1) := by
-- proof
  subst h
  apply PermuteTail.as.Rotate

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : n = s.length)
  (X : NDArray α s) :
-- imply
  X.permuteTail n ≃ X.rotate (n - 1) := by
-- proof
  subst h
  apply PermuteTail.as.Rotate.ndarray


-- created on 2025-10-18
-- updated on 2026-12-20
