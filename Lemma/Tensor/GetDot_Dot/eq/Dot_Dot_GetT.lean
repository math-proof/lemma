import Lemma.Tensor.GetDot.eq.DotGet
import Lemma.Tensor.GetDot.eq.DotGetS
import Lemma.Tensor.GetT.eq.Select
open Bool Tensor


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (L : Tensor α [l, m])
  (M : Tensor α [m, n])
  (N : Tensor α [n, o])
  (i : Fin l)
  (j : Fin o) :
-- imply
  (L ⬝ᵥ (M ⬝ᵥ N))[i, j] = L[i] ⬝ᵥ (M ⬝ᵥ Nᵀ[j]) := by
-- proof
  simp [GetElem.getElem]
  erw [GetDot.eq.DotGetS.fin]
  congr 1
  conv_lhs => erw [GetT.eq.Select]
  apply Eq.of.All_EqGetS.fin
  intro k
  conv_lhs => erw [GetSelect_1.eq.Cast_Get.of.Lt.GtGet_0.GtLength_0 (by simp) (by simp) (by simp; exact k.isLt)]
  apply EqCast.of.SEq
  conv_lhs => erw [GetDot.eq.DotGetS.fin]
  conv_rhs => erw [GetDot.eq.DotGet.une.fin]
  rfl

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (L : NDArray α [l, m])
  (M : NDArray α [m, n])
  (N : NDArray α [n, o])
  (i : Fin l)
  (j : Fin o) :
-- imply
  (L ⬝ᵥ (M ⬝ᵥ N))[i, j] = L[i] ⬝ᵥ (M ⬝ᵥ N.T[j]) := by
-- proof
  erw [GetDot.eq.DotGetS.ndarray]
  congr 1
  simp [GetElem.getElem]
  conv_lhs => erw [GetT.eq.Select.ndarray]
  apply Eq.of.All_EqGetS.ndarray
  intro k
  simp [GetElem.getElem]
  conv_lhs => erw [GetSelect_1.eq.Cast_Get.of.Lt.GtGet_0.GtLength_0.ndarray (by simp) (by simp) (by simp)]
  apply EqCast.of.SEq
  apply SEq.of.Eq
  have hk : k.val < m := by simp
  have hL := GetDot.eq.DotGetS.ndarray M N ⟨k.val, hk⟩ j
  have hR := GetDot.eq.DotGet.ndarray_une M N.T[j] ⟨k.val, hk⟩
  simp [GetElem.getElem] at hL hR
  exact hL.trans hR.symm


-- created on 2026-07-09
-- updated on 2026-12-28
