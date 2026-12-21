import Lemma.Tensor.EqStack_Get
import Lemma.Tensor.GtLength.of.GtLength_0
open Tensor


@[path]
private lemma main
-- given
  (h : s.length > 0)
  (X : Tensor α s) :
-- imply
  [i < s[0]] X[i]'(GtLength.of.GtLength_0 h X i) ≃ X := by
-- proof
  match s with
  | [] =>
    contradiction
  | n :: s =>
    simp
    erw [EqStack_Get]

@[path]
private lemma ndarray
-- given
  (h : s.length > 0)
  (X : NDArray α s) :
-- imply
  [i : s[0]] X[i]'(GtLength.of.GtLength_0.ndarray h X i) ≃ X := by
-- proof
  match s with
  | [] =>
    contradiction
  | n :: s =>
    simp
    erw [EqStack_Get.ndarray]


-- created on 2025-11-11
-- updated on 2026-12-21
