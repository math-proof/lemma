import Instance.Data.Tensor.Tensor
import Lemma.Nat.Eq_0.of.Lt_1
import Lemma.Tensor.EqLengthUnsqueeze_0'1
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Tensor.GetCast.as.Get.of.Eq
import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Bool.EqCast.of.SEq
import Lemma.Tensor.Unsqueeze.eq.TensorMap_FunGetData
import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.Vector.Eq.is.All_EqGetS
import Lemma.Vector.EqGetMapRange
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetArraySlice.eq.Get_Add.of.Lt_Min_Sub
open Bool Nat Vector Tensor Fin


/--
attribute generated:
- [path](?lemma=Tensor.EqGetUnsqueeze_0)
- [fin](?lemma=Tensor.EqGetUnsqueeze_0.fin)
-/
@[path, fin]
private lemma main
-- given
  (X : Tensor α s) :
-- imply
  (X.unsqueeze 0)[0]'(by rw [Tensor.EqLengthUnsqueeze_0'1]; omega) = X := by
-- proof
  simp [Unsqueeze.eq.TensorMap_FunGetData]
  cases X
  simp [GetElem.getElem]
  simp [Tensor.get]
  simp [Tensor.toVector]
  simp only [GetElem.getElem]
  erw [Tensor.GetCast.eq.Cast_Get.of.Eq.fin (by grind)]
  apply EqCast.of.SEq
  erw [GetMap.eq.UFnGet.fin]
  apply SEq.of.SEqDataS.Eq (by simp)
  simp
  apply SEqCast.of.SEq.Eq (by simp)
  apply SEq.of.Eq
  unfold List.Vector.splitAt
  simp
  apply Eq.of.All_EqGetS
  intro i
  unfold List.Vector.unflatten
  simp [List.Vector.get]
  simp only [GetElem.getElem]
  simp [GetCast.eq.Get.of.Eq.fin]
  rw [GetArraySlice.eq.Get_Add.of.Lt_Min_Sub.fin (by simp; grind)]
  erw [EqGetMapRange.fin]
  simp only [GetElem.getElem]
  simp [List.Vector.get]
  congr
  apply EqCastCongrArgFin.Eq
  repeat simp

@[path]
private lemma ndarray
-- given
  (X : NDArray α s) :
-- imply
  (X.unsqueeze 0)[0]'(by rw [Tensor.EqLengthUnsqueeze_0'1.ndarray]; omega) = X := by
-- proof
  apply congrArg NDArray.mk
  funext i
  simp only [NDArray.unsqueeze, NDArray.reshape]
  split
  ·
    rename_i h0
    exact Fin.elim0 (h0 ▸ i)
  ·
    apply congrArg X.data
    apply Fin.ext
    simpa using Nat.mod_eq_of_lt (by simpa using i.isLt)

@[path, fin]
private lemma nat
  {X : Tensor α s}
-- given
  (z : Fin ((X.unsqueeze 0).length)) :
-- imply
  (X.unsqueeze 0)[z]'(by grind) = X := by
-- proof
  have h_z := z.isLt
  simp only [Tensor.EqLengthUnsqueeze_0'1] at h_z
  have h_z := Eq_0.of.Lt_1 h_z
  have h_z := Eq_Fin.of.EqVal h_z
  simp [h_z]
  have := main X
  aesop

@[path]
private lemma ndarray_nat
  {X : NDArray α s}
-- given
  (z : Fin ((X.unsqueeze 0).length)) :
-- imply
  (X.unsqueeze 0)[z]'(by grind) = X := by
-- proof
  have h_z := z.isLt
  simp only [Tensor.EqLengthUnsqueeze_0'1.ndarray] at h_z
  have h_z : z.val = 0 := by omega
  have hz : z = ⟨0, by omega⟩ := Fin.ext h_z
  rw [hz]
  exact ndarray X


-- created on 2025-07-11
-- updated on 2026-12-20
