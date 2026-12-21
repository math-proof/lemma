import Lemma.Tensor.SEqPermuteTailPermuteHead.of.Ne_Nil
import Lemma.Tensor.SEqPermuteTail_0
import Lemma.Tensor.SEqPermuteHead_0
open Tensor


@[path]
private lemma main
-- given
  (X : Tensor α s) :
-- imply
  (X.permuteHead s.length).permuteTail s.length ≃ X := by
-- proof
  if h_s : s = [] then
    subst h_s
    simp
    have := SEqPermuteTail_0 (X.permuteHead 0)
    apply this.trans
    apply SEqPermuteHead_0
  else
    apply SEqPermuteTailPermuteHead.of.Ne_Nil h_s

@[path]
private lemma ndarray
-- given
  (X : NDArray α s) :
-- imply
  (X.permuteHead s.length).permuteTail s.length ≃ X := by
-- proof
  if h_s : s = [] then
    subst h_s
    simp
    have := SEqPermuteTail_0.ndarray (X.permuteHead 0)
    apply this.trans
    apply SEqPermuteHead_0.ndarray
  else
    apply SEqPermuteTailPermuteHead.of.Ne_Nil.ndarray h_s


-- created on 2025-10-20
-- updated on 2026-12-21
