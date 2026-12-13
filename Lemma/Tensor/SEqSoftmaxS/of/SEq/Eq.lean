import Lemma.Tensor.SEqSoftmaxS.of.SEq
open Tensor


@[path]
private lemma main
  [Exp α]
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h_i : i = i')
  (h : A ≃ B) :
-- imply
  A.softmax i ≃ B.softmax i' := by
-- proof
  subst h_i
  apply SEqSoftmaxS.of.SEq h

@[path]
private lemma ndarray
  [Exp α]
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h_i : i = i')
  (h : A ＝ B) :
-- imply
  (A.softmax i) ＝ (B.softmax i') := by
-- proof
  subst h_i
  apply SEqSoftmaxS.of.SEq.ndarray h


-- created on 2025-10-31
-- updated on 2026-12-14
