import Lemma.Tensor.SEqPermuteTailS.of.SEq
open Tensor


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h_i : i = i')
  (h : A ≃ B) :
-- imply
  A.permuteTail i ≃ B.permuteTail i' := by
-- proof
  subst h_i
  apply SEqPermuteTailS.of.SEq h

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h_i : i = i')
  (h : A ＝ B) :
-- imply
  (A.permuteTail i) ＝ (B.permuteTail i') := by
-- proof
  subst h_i
  apply SEqPermuteTailS.of.SEq.ndarray h


-- created on 2025-10-26
-- updated on 2026-12-14
