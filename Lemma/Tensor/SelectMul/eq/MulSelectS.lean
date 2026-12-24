import Lemma.Tensor.GetCast.as.Get.of.Eq.GtLength_0
import Lemma.Tensor.PermuteMul.eq.MulPermuteS__Neg
import Lemma.Tensor.Select.as.GetPermute
open List Tensor
set_option maxHeartbeats 500000
attribute [local irreducible] List.prod


@[path]
private lemma main
  [Mul α]
  {d : Fin s.length}
-- given
  (A B : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (A * B).select d i = A.select d i * B.select d i := by
-- proof
  simp [Select.eq.Cast_GetPermute]
  have h_s := Permute__Neg.eq.Cons_EraseIdx d
  have h_i := i.isLt
  repeat erw [← GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (by simp; grind) h_s _ ⟨i, by rwa [GetPermute__Neg.eq.Get]⟩ (s' := (s[d] :: s.eraseIdx d))]
  simp
  have h_all := GetMul.eq.MulGetS.of.GtGet_0.GtLength_0.fin (s := s[d] :: s.eraseIdx d) (i := i) (by simp) (by simp) (α := α)
  simp at h_all
  erw [← h_all]
  congr
  rw [PermuteMul.eq.MulPermuteS__Neg]
  rw [Cast_Mul.eq.MulCastS.of.Eq h_s]
  rw [PermuteMul.eq.MulPermuteS__Neg]
  apply Cast_Mul.eq.MulCastS.of.Eq h_s

@[path]
private lemma ndarray
  [Mul α]
  {d : Fin s.length}
-- given
  (A B : NDArray α s)
  (i : Fin s[d]) :
-- imply
  (A * B).select d i = A.select d i * B.select d i := by
-- proof
  simp [Select.eq.Cast_GetPermute.ndarray]
  have h_s := Permute__Neg.eq.Cons_EraseIdx d
  have h_i := i.isLt
  repeat erw [← GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray (by simp; grind) h_s _ ⟨i, by rwa [GetPermute__Neg.eq.Get]⟩ (s' := (s[d] :: s.eraseIdx d))]
  simp
  have h_all := GetMul.eq.MulGetS.of.GtGet_0.GtLength_0.ndarray (s := s[d] :: s.eraseIdx d) (i := i) (by simp) (by simp) (α := α)
  simp at h_all
  erw [← h_all]
  simp only [GetElem.getElem]
  congr
  rw [PermuteMul.eq.MulPermuteS__Neg.ndarray]
  rw [Cast_Mul.eq.MulCastS.of.Eq.ndarray h_s]
  rw [PermuteMul.eq.MulPermuteS__Neg.ndarray]
  apply Cast_Mul.eq.MulCastS.of.Eq.ndarray h_s


-- created on 2025-12-01
-- updated on 2026-12-24
