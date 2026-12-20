import Lemma.Tensor.SEqPermuteTail_0
import Lemma.Tensor.SEqPermuteTail_1
open Tensor


@[path]
private lemma main
-- given
  (h : n ≤ 1)
  (X : Tensor α s) :
-- imply
  X.permuteTail n ≃ X := by
-- proof
  match n with
  | 0 =>
    simp
    apply SEqPermuteTail_0
  | n + 1 =>
    have := h
    simp_all
    subst n
    simp
    apply SEqPermuteTail_1

@[path]
private lemma ndarray
-- given
  (h : n ≤ 1)
  (X : NDArray α s) :
-- imply
  X.permuteTail n ≃ X := by
-- proof
  match n with
  | 0 =>
    simp
    apply SEqPermuteTail_0.ndarray
  | n + 1 =>
    have := h
    simp_all
    subst n
    simp
    apply SEqPermuteTail_1.ndarray


-- created on 2025-10-31
-- updated on 2026-12-20
