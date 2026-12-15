import Lemma.List.EqSetInsertIdxEraseIdx.of.Eq_Get.GtLength
import Lemma.Tensor.DataCast.as.Data.of.Eq
import Lemma.Tensor.DataKeepdim.as.FlattenMapSplitAtCast_Data
import Lemma.Tensor.Keepdim.eq.Cast.of.LeLength
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetRepeat.eq.Get_Mod
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
open Fin List Nat Tensor Vector


@[path]
private lemma main
  [Add α]
-- given
  (X : Tensor α s)
  (δ : α)
  (d : ℕ) :
-- imply
  X + δ = X + (⟨List.Vector.replicate (s.eraseIdx d).prod δ⟩ : Tensor α (s.eraseIdx d)).keepdim := by
-- proof
  if h : s.length > d then
    conv_lhs => simp [HAdd.hAdd]
    apply Eq.of.EqDataS
    rw [DataAdd.eq.AddDataS]
    rw [DataKeepdim.eq.Cast_FlattenMapSplitAtCast_Data (d := ⟨d, h⟩)]
    ext t
    have h_t := t.isLt
    simp
    rw [GetAdd.eq.AddGetS.fin]
    have h_prod : (((s.eraseIdx d).insertIdx d 1).take d).prod * (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod) = s.prod := by
      simp [Mul_Mul.eq.MulMul.comm]
      rw [MulProdInsertIdxEraseIdx.eq.Prod.of.GtLength]
    rw [GetCast.eq.Get.of.Eq.fin h_prod]
    simp only [← h_prod] at h_t
    let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.of.Lt_Mul h_t
    simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
    simp [GetRepeat.eq.Get_Mod.fin]
    simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    rw [GetCast.eq.Get.of.Eq.fin]
    ·
      simp [HAdd.hAdd]
    ·
      rw [ProdInsertIdx.eq.Prod]
  else
    have h := Le.of.NotGt h
    rw [Keepdim.eq.Cast.of.LeLength h]
    have h_s := EqEraseIdx.of.LeLength h
    conv_lhs => simp [HAdd.hAdd]
    apply Eq.of.EqDataS
    simp [DataAdd.eq.AddDataS]
    ext t
    rw [GetAdd.eq.AddGetS.fin]
    rw [DataCast.eq.Cast_Data.of.Eq h_s]
    rw [GetCast.eq.Get.of.Eq.fin]
    .
      simp [HAdd.hAdd]
    .
      rw [h_s]

@[path]
private lemma ndarray
  [Add α]
-- given
  (X : NDArray α s)
  (δ : α)
  (d : ℕ) :
-- imply
  X + δ = X + (⟨fun _ => δ⟩ : NDArray α (s.eraseIdx d)).keepdim := by
-- proof
  have hδ : X + δ = X + (⟨fun _ => δ⟩ : NDArray α s) := rfl
  rw [hδ]
  have hcast {u v : List ℕ} (h : u = v) (i : Fin v.prod) :
    (cast (congrArg (NDArray α) h) (⟨fun _ => δ⟩ : NDArray α u)).data i = δ := by
    cases h
    rfl
  have hcast_repeat {u v : List ℕ} (h : u = v) {m : ℕ} (hp : m = u.prod) (i : Fin v.prod) :
    (cast (congrArg (NDArray α) h)
      (⟨cast (congrArg (fun k => Fin k → α) hp) (fun _ : Fin m => δ)⟩ : NDArray α u)).data i = δ := by
    cases h
    cases hp
    rfl
  have hR : (⟨fun _ => δ⟩ : NDArray α s) =
      (⟨fun _ => δ⟩ : NDArray α (s.eraseIdx d)).keepdim := by
    unfold NDArray.keepdim
    split_ifs with h
    ·
      apply congrArg NDArray.mk
      funext i
      if hz : s.prod = 0 then
        exact Fin.elim0 (Fin.cast hz i)
      else
        have he : (s.eraseIdx d).prod ≠ 0 := by
          intro h0
          apply hz
          rw [Prod.eq.MulProdEraseIdx.of.GtLength h, h0, MulZeroClass.zero_mul]
        have h0not : ¬(0 ∈ s.eraseIdx d) := fun h0 =>
          he (List.prod_eq_zero_iff.mpr h0)
        simp [NDArray.repeat, NDArray.unsqueeze, NDArray.reshape, Function.repeat, h0not]
        unfold Function.flatten Function.replicate Function.splitAt
        dsimp only
        simp only [eqRec_eq_cast]
        have h_prod : (((s.eraseIdx d).insertIdx d 1).take d).prod * (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod) = s.prod := by
          simp [Mul_Mul.eq.MulMul.comm]
          rw [MulProdInsertIdxEraseIdx.eq.Prod.of.GtLength h]
        have hd := GtLengthInsertIdxEraseIdx.of.GtLength h 1
        have hget : ((s.eraseIdx d).insertIdx d 1)[d]'hd = 1 := by simp
        have hx : s[d] * ((s.eraseIdx d).insertIdx d 1)[d]'hd = s[d] := by
          rw [hget, mul_one]
        have hE' := EqSetInsertIdxEraseIdx.of.Eq_Get.GtLength h hx 1
        exact (hcast_repeat hE' (h_prod.trans (congrArg List.prod hE').symm) i).symm
    ·
      apply congrArg NDArray.mk
      funext i
      exact (hcast (EqEraseIdx.of.LeLength (Le.of.NotGt h)) i).symm
  rw [hR]


-- created on 2025-12-04
-- updated on 2026-12-15
