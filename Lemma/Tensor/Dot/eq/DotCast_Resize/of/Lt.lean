import Lemma.Bool.Cast.of.SEq.Eq
import Lemma.Nat.EqMax.of.Lt
import Lemma.Tensor.Einsum.as.Tensordot.of.GeLength_2.GeLength_2
import Lemma.Tensor.Einsum.as.Tensordot.of.Get_SubLength.GeLength_2.GeLength_2
import Instance.LinearAlgebra.Matrix.Matmul
import Def.Tensor.Tensor_Set.Nat.FinLength
open Bool Nat Tensor Vector
set_option maxHeartbeats 250000


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h : k < n')
  (X : Tensor α [n, k])
  (Y : Tensor α [n', k']) :
-- imply
  X ⬝ᵥ Y = (X.resize ⟨1, by grind⟩ n') ⬝ᵥ Y := by
-- proof
  have hmax : k ⊔ n' = n' := EqMax.of.Lt h
  unfold Tensor.resize
  simp [Dot.dot]
  conv_rhs => rw [Einsum.eq.Cast_Tensordot.of.Get_SubLength.GeLength_2.GeLength_2 (by simp) (by simp) (by simp)]
  rw [Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2 (by simp) (by simp)]
  apply Cast.of.SEq.Eq
  ·
    simp [List.broadcast_shape, List.matmul_shape]
  ·
    simp
    erw [hmax]
    rw [Resize.eq.Cast_OfVectorMapToVector.of.GtVal_0 _ (by simp)]
    simp
    apply SEq.of.Eq
    apply Tensordot.of.SEq.SEq
    .
      apply SEq.of.SEqDataS.Eq
      ·
        simp
      ·
        simp
        apply SEq_Cast.of.SEq.Eq (by simp)
        apply SEq.of.All_EqGetS.Eq.fin (by simp)
        intro t
        have h_t := t.isLt
        erw [DataOfVector.eq.FlattenMapData]
        repeat erw [GetFlatten.eq.Get.of.Lt_Mul (by grind)]
        rw [GetMap.eq.UFnGet.fin]
        conv_rhs => erw [GetMap.eq.UFnGet.fin]
        conv_lhs => erw [GetMap.eq.UFnGet.fin]
        simp
        have h_t' : t < X.length * n' := by simpa [Tensor.length] using h_t
        have h_div := LtDiv.of.Lt_Mul h_t'
        have h_mod := LtMod.of.Lt_Mul h_t'
        erw [GetToVector.eq.Get.fin (i := ⟨t / n', h_div⟩)]
        erw [DataResize.eq.Cast_FlattenMapSplitAtData]
        erw [GetCast.eq.Get.of.Eq.fin (by simp)]
        simp
        rw [GetResize.eq.Ite_Get_Mod.fin]
        simp
        split_ifs with h_it
        ·
          erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          erw [GetFlatten.eq.Get.of.Lt_Mul (by simp [h_mod])]
          simp
          erw [GetResize.eq.Ite_Get_Mod.fin]
          split_ifs with h_it'
          ·
            simp
            erw [GetCast.eq.Get.of.Eq.fin (by simp)]
            erw [GetArraySlice.eq.Get_Add.of.Lt_Min_Sub.fin (by simp; apply Nat.mod_lt; grind)]
            simp
            erw [GetCast.eq.Get.of.Eq.fin (by simp)]
            erw [DataGet.eq.GetUnflattenData.fin]
            erw [GetUnflatten.eq.Get_AddMul.fin]
            simp
          ·
            grind
        ·
          obtain h_eq | h_lt := Nat.eq_or_lt_of_le (Nat.div_mul_le_self n' k)
          ·
            grind
          ·
            erw [GetFlatten.eq.Get.of.Lt_Mul (by grind)]
            erw [GetMap.eq.UFnGet.fin]
            erw [GetResize.eq.Ite_Get_Mod.fin]
            simp
            grind
    ·
      apply SEqResize.of.Eq_Get (i := ⟨0, by grind⟩)
      simp

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h : k < n')
  (X : NDArray α [n, k])
  (Y : NDArray α [n', k']) :
-- imply
  X ⬝ᵥ Y = (X.resize ⟨1, by grind⟩ n') ⬝ᵥ Y := by
-- proof
  have hmax : k ⊔ n' = n' := EqMax.of.Lt h
  simp [Dot.dot]
  let XR : NDArray α [n, n'] := cast (by grind) (X.resize ⟨1, by grind⟩ n')
  change NDArray.einsum X Y = NDArray.einsum XR Y
  conv_rhs => rw [Einsum.eq.Cast_Tensordot.of.Get_SubLength.GeLength_2.GeLength_2.ndarray (by simp) (by simp) (by simp)]
  rw [Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2.ndarray (by simp) (by simp)]
  apply Cast.of.SEq.Eq
  ·
    simp [List.broadcast_shape, List.matmul_shape]
  ·
    simp
    erw [hmax]
    apply SEq.of.Eq
    apply Tensordot.of.SEq.SEq.ndarray
    ·
      apply SEq.of.Eq
      simp only [XR]
      rw [ResizeCast.eq.Cast_Resize.of.Eq.ndarray (h_s := rfl)]
      simp
    ·
      simp
      apply SEqResize.of.Eq_Get.ndarray (i := ⟨0, by simp⟩)
      simp


-- created on 2026-07-10
-- updated on 2026-12-25
