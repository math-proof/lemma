import Lemma.Tensor.SEqPermuteTail_0
import Lemma.Tensor.SEqPermuteHeadPermuteTail.of.Ne_Nil
open Tensor


@[path]
private lemma main
-- given
  (X : Tensor α s) :
-- imply
  (X.permuteTail s.length).permuteHead s.length ≃ X := by
-- proof
  if h_s : s = [] then
    subst h_s
    simp
    have := SEqPermuteHead_0 (X.permuteTail 0)
    apply this.trans
    apply SEqPermuteTail_0
  else
    apply SEqPermuteHeadPermuteTail.of.Ne_Nil h_s

@[path]
private lemma ndarray
-- given
  (X : NDArray α s) :
-- imply
  (X.permuteTail s.length).permuteHead s.length ≃ X := by
-- proof
  if h_s : s = [] then
    subst h_s
    simp
    have := SEqPermuteHead_0.ndarray (X.permuteTail 0)
    apply this.trans
    apply SEqPermuteTail_0.ndarray
  else
    apply SEqPermuteHeadPermuteTail.of.Ne_Nil.ndarray h_s


-- created on 2025-10-26
-- updated on 2026-12-21
