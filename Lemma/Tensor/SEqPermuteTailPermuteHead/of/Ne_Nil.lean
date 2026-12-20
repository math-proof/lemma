import Lemma.List.Ne_Nil.is.GeLength_1
import Lemma.Tensor.SEqPermuteTailPermuteHead.of.GtLength_1
import Lemma.Tensor.SEqPermuteTail_1
import Lemma.Tensor.SEqPermuteHead_1
open List Tensor Bool


@[path]
private lemma main
-- given
  (h : s ≠ [])
  (X : Tensor α s) :
-- imply
  (X.permuteHead s.length).permuteTail s.length ≃ X := by
-- proof
  if h_s : s.length = 1 then
    rw [h_s]
    have h_head := SEqPermuteHead_1 X
    symm
    apply h_head.symm.trans
    apply (SEqPermuteTail_1 (X.permuteHead 1)).symm.trans
    rfl
  else
    have h := GeLength_1.of.Ne_Nil h
    apply SEqPermuteTailPermuteHead.of.GtLength_1
    omega

@[path]
private lemma ndarray
-- given
  (h : s ≠ [])
  (X : NDArray α s) :
-- imply
  (X.permuteHead s.length).permuteTail s.length ≃ X := by
-- proof
  if h_s : s.length = 1 then
    rw [h_s]
    have h_head := SEqPermuteHead_1.ndarray X
    symm
    apply h_head.symm.trans
    apply (SEqPermuteTail_1.ndarray (X.permuteHead 1)).symm.trans
    rfl
  else
    have h := GeLength_1.of.Ne_Nil h
    apply SEqPermuteTailPermuteHead.of.GtLength_1.ndarray
    omega


-- created on 2025-10-20
-- updated on 2026-12-20
