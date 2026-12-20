import Lemma.Tensor.SEqPermuteHead_0
import Lemma.Tensor.SEqPermuteHead_1
open Tensor


@[path]
private lemma main
-- given
  (h : n ≤ 1)
  (X : Tensor α s) :
-- imply
  X.permuteHead n ≃ X := by
-- proof
  match n with
  | 0 =>
    simp
    apply SEqPermuteHead_0
  | n + 1 =>
    have := h
    simp_all
    subst n
    simp
    apply SEqPermuteHead_1

@[path]
private lemma ndarray
-- given
  (h : n ≤ 1)
  (X : NDArray α s) :
-- imply
  X.permuteHead n ≃ X := by
-- proof
  match n with
  | 0 =>
    simp
    apply SEqPermuteHead_0.ndarray
  | n + 1 =>
    have := h
    simp_all
    subst n
    simp
    apply SEqPermuteHead_1.ndarray


-- created on 2025-11-01
-- updated on 2026-12-20
