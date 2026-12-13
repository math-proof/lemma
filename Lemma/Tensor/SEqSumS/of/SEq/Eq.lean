import Lemma.Tensor.SEqSumS.of.SEq
open Tensor


@[path]
private lemma main
  [Add α] [Zero α]
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h_i : i = i')
  (h : A ≃ B) :
-- imply
  A.sum i ≃ B.sum i' := by
-- proof
  subst h_i
  apply SEqSumS.of.SEq h

@[path]
private lemma ndarray
  [Add α] [Zero α]
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h_i : i = i')
  (h : A ＝ B) :
-- imply
  (A.sum i) ＝ (B.sum i') := by
-- proof
  subst h_i
  apply SEqSumS.of.SEq.ndarray h


-- created on 2025-10-31
-- updated on 2026-12-14
