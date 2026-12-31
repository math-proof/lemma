import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop
import Lemma.Nat.Eq.Eq.of.AddMul.Lt.Lt
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.Get
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Nat.Mod.eq.Sub
import Lemma.Nat.EqMin.of.Ge
open Vector Nat Tensor Bool List Fin Set


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h : s.length ≤ n)
  (X : Tensor α s) :
-- imply
  X.permuteTail n ≃ X.rotate (s.length - 1) := by
-- proof
  simp [Tensor.permuteTail, Tensor.rotate]
  have h_rotate := Rotate.eq.AppendDrop__Take s (s.length - 1)
  have h₀ := Sub.eq.Zero.of.Le h
  have h_min := EqMin.of.Ge h
  apply SEq.of.SEqDataS.Eq
  ·
    simp_all
  ·
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp
    ·
      simp [h_rotate]
    ·
      apply SEq.of.All_EqGetS.Eq
      ·
        intro t
        have h_t := t.isLt
        let ⟨z, t', h_zt⟩ := Any_Eq_AddMul.Lt_Mul h_t
        simp [GetFlatten.eq.Get.of.Eq_AddMul h_zt]
        have h_z := z.isLt
        simp [h₀] at h_z
        simp [h_z] at ⊢ h_zt
        simp [h₀, h_min] at h_t
        rw [h_rotate, ProdAppend.eq.MulProdS] at h_t
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        rw [GetFlatten.eq.Get.of.Eq_AddMul h_qr]
        simp only [GetElem.getElem]
        rw [GetCast.eq.Get.of.Eq.fin (by simp_all)]
        have h_t' := t'.isLt
        simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_t'
        let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_t'
        rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
        repeat rw [GetTranspose.eq.Get.fin]
        have h_eq := (h_zt.trans h_q'r').symm.trans h_qr
        simp [h_min, h₀] at h_eq
        have h_r' := r'.isLt
        simp [h_min, h₀] at h_r'
        have h_r := r.isLt
        simp at h_r
        let ⟨h_i, h_j⟩ := Eq.Eq.of.AddMul.Lt.Lt h_r h_r' h_eq
        repeat rw [Get]
        simp [h_i, h_j]
        repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop]
        simp [h₀, h_min]
      ·
        simp [h₀, h_min]
        rw [Mod.eq.Sub] at h_rotate
        simp [h_rotate]

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : s.length ≤ n)
  (X : NDArray α s) :
-- imply
  X.permuteTail n ≃ X.rotate (s.length - 1) := by
-- proof
  have h_rotate := Rotate.eq.AppendDrop__Take s (s.length - 1)
  have h₀ := Sub.eq.Zero.of.Le h
  have h_min := EqMin.of.Ge h
  apply (SEq.is.SEqDataS.of.Eq.ndarray
    (A := X.permuteTail n) (B := X.rotate (s.length - 1)) _).mpr
  simp only [NDArray.permuteTail, NDArray.rotate, _root_.cast_cast]
  unfold Function.map Function.transpose
  apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
  · simp
  · simp [h_rotate]
  ·
    have h_shape :
      (s.take (s.length - n)).prod * ((s.drop (s.length - n)).rotate (n ⊓ s.length - 1)).prod =
      (s.drop ((s.length - 1) % s.length)).prod * (s.take ((s.length - 1) % s.length)).prod := by
      simp [h₀, h_min, h_rotate]
    apply SEq.of.All_EqGetS.Eq.fun h_shape
    ·
      intro t
      have h_t := t.isLt
      let ⟨z, t', h_zt⟩ := Any_Eq_AddMul.Lt_Mul h_t
      have hgetL := GetFlatten.eq.Get.of.Eq_AddMul.fun
        (v := fun z t' => (NDArray.rotate
          (X := ⟨Function.splitAt X.data (s.length - n) z⟩)
          (n ⊓ s.length - 1)).data t') h_zt
      simp only [GetElem.getElem, NDArray.rotate, _root_.cast_cast] at hgetL ⊢
      unfold Function.transpose at hgetL
      rw [hgetL]
      have h_z := z.isLt
      simp [h₀] at h_z
      have hz0 : z = ⟨0, by simp [h₀]⟩ := Fin.ext h_z
      subst z
      simp at h_zt
      have hprodRow :
        ((s.drop (s.length - n)).drop ((n ⊓ s.length - 1) % (s.drop (s.length - n)).length)).prod * ((s.drop (s.length - n)).take ((n ⊓ s.length - 1) % (s.drop (s.length - n)).length)).prod =
        ((s.drop (s.length - n)).rotate (n ⊓ s.length - 1)).prod := by
        rw [Rotate.eq.AppendDrop__Take (s.drop (s.length - n)) (n ⊓ s.length - 1)]
        simp [List.prod_append]
      have hcast := GetCast.eq.Get.of.Eq.fun
        (v := Function.flatten fun j i => Function.splitAt
          (Function.splitAt X.data (s.length - n) ⟨0, by simp [h₀]⟩)
          ((n ⊓ s.length - 1) % (s.drop (s.length - n)).length) i j)
        (i := t') hprodRow
      rw [hcast]
      simp [h₀, h_min] at h_t
      rw [h_rotate, ProdAppend.eq.MulProdS] at h_t
      let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
      have hgetR := GetFlatten.eq.Get.of.Eq_AddMul.fun
        (v := fun q r => Function.splitAt X.data ((s.length - 1) % s.length) r q)
        (t := (Fin.cast h_shape t).val) (i := q) (j := r) h_qr
      simp only [GetElem.getElem] at hgetR ⊢
      rw [hgetR]
      have h_t' := t'.isLt
      simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_t'
      let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_t'
      have hgetL' := GetFlatten.eq.Get.of.Eq_AddMul.fun
        (v := fun q' r' => Function.splitAt
          (Function.splitAt X.data (s.length - n) ⟨0, by simp [h₀]⟩)
          ((n ⊓ s.length - 1) % (s.drop (s.length - n)).length) r' q')
        (t := (Fin.cast hprodRow.symm t').val) h_q'r'
      simp only [GetElem.getElem] at hgetL' ⊢
      rw [hgetL']
      have h_eq := (h_zt.trans h_q'r').symm.trans h_qr
      simp [h_min, h₀] at h_eq
      have h_r' := r'.isLt
      simp [h_min, h₀] at h_r'
      have h_r := r.isLt
      simp at h_r
      let ⟨h_i, h_j⟩ := Eq.Eq.of.AddMul.Lt.Lt h_r h_r' h_eq
      have hsplitInner := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
        (v := Function.splitAt X.data (s.length - n) ⟨0, by simp [h₀]⟩)
        (d := (n ⊓ s.length - 1) % (s.drop (s.length - n)).length) r' q'
      simp only [GetElem.getElem] at hsplitInner
      rw [hsplitInner]
      have hsplit := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
        (v := X.data) (d := (s.length - 1) % s.length) r q
      simp only [GetElem.getElem] at hsplit
      rw [hsplit]
      simp only [h_i, h_j]
      unfold Function.splitAt
      simp only [h₀, h_min]
      have hmod : (s.length - 1) % s.length = s.length - 1 := by
        rw [Mod.eq.Sub]
      simp only [hmod]
      apply congrArg X.data
      apply Fin.ext
      simp
  · simp [h₀, h_min]


-- created on 2025-10-17
-- updated on 2026-12-18
