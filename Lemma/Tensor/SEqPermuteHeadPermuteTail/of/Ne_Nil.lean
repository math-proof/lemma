import Lemma.List.Ne_Nil.is.GeLength_1
import Notation.Data.Tensor.Permute
import Lemma.Tensor.SEqPermuteHeadPermuteTail.of.GtLength_1
import Lemma.Tensor.SEqPermuteHeadS.of.SEq.Eq
import Lemma.Tensor.SEqPermuteTailS.of.SEq.Eq
import Lemma.Tensor.SEqPermuteTail_1
open List Tensor


@[path]
private lemma main
-- given
  (h : s ≠ [])
  (X : Tensor α s) :
-- imply
  (X.permuteTail s.length).permuteHead s.length ≃ X := by
-- proof
  if h_s : s.length = 1 then
    have h_tail := SEqPermuteTail_1 X
    symm
    apply h_tail.symm.trans
    apply (SEqPermuteHead_1 (X.permuteTail 1)).symm.trans
    apply SEqPermuteHeadS.of.SEq.Eq
    ·
      aesop
    ·
      apply SEqPermuteTailS.of.SEq.Eq
      ·
        aesop
      ·
        rfl
  else
    have h := GeLength_1.of.Ne_Nil h
    apply SEqPermuteHeadPermuteTail.of.GtLength_1
    omega

@[path]
private lemma ndarray
-- given
  (h : s ≠ [])
  (X : NDArray α s) :
-- imply
  (X.permuteTail s.length).permuteHead s.length ≃ X := by
-- proof
  if h_s : s.length = 1 then
    have h_tail := SEqPermuteTail_1.ndarray X
    symm
    apply h_tail.symm.trans
    apply (SEqPermuteHead_1.ndarray (X.permuteTail 1)).symm.trans
    apply SEqPermuteHeadS.of.SEq.Eq.ndarray
    ·
      aesop
    ·
      apply SEqPermuteTailS.of.SEq.Eq.ndarray
      ·
        aesop
      ·
        change SEq _ _
        exact ⟨rfl, HEq.rfl⟩
  else
    have h := GeLength_1.of.Ne_Nil h
    apply SEqPermuteHeadPermuteTail.of.GtLength_1.ndarray
    omega


-- created on 2025-10-26
-- updated on 2026-12-20
