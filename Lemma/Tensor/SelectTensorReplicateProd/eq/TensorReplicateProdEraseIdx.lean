import Lemma.Bool.SEq.is.EqCast.of.Eq
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.List.MulLength_MulProdTake.eq.ProdEraseIdx.Lt_Get.GtLength
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetGetSlice.eq.Get.of.GtGet.GtLength
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Bool Fin List Nat Tensor Vector


@[path]
private lemma main
  {d : Fin s.length}
-- given
  (i : Fin s[d])
  (a : α) :
-- imply
  (⟨List.Vector.replicate s.prod a⟩ : Tensor α s).select d i = ⟨List.Vector.replicate (s.eraseIdx d).prod a⟩ := by
-- proof
  have h_i := i.isLt
  apply Eq.of.EqDataS
  simp [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
  have h_length_slice : (⟨↑↑i, ↑(s.take (↑d + 1)).prod, ↑s[d]⟩ : Slice).length (s.take (↑d + 1)).prod * (s.drop (↑d + 1)).prod = (s.eraseIdx ↑d).prod := by
    simp
    rw [MulLength_MulProdTake.eq.ProdEraseIdx.Lt_Get.GtLength]
    grind
  apply EqCast.of.SEq.Eq h_length_slice
  apply SEq.of.All_EqGetS.Eq.fin h_length_slice
  intro t
  have h_t := t.isLt
  simp
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
  have h_q := q.isLt
  simp at h_q
  rw [LengthSlice_Mul.eq.ProdTake.of.GtGet.GtLength d.isLt h_i] at h_q
  let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
  have h_prod := ProdTake_Add_1.eq.Mul_ProdTake.GtLength d.isLt
  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
  rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
  simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]

@[path]
private lemma ndarray
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (i : Fin s[d])
  (a : α) :
-- imply
  (⟨fun _ => a⟩ : NDArray α s).select d i = ⟨fun _ => a⟩ := by
-- proof
  apply congrArg NDArray.mk
  funext j
  have hflat : @Function.flatten
    (Slice.length ⟨i.val, (s.take (d.val + 1)).prod, s[d]⟩ (s.take (d.val + 1)).prod)
    (s.drop (d.val + 1)).prod α
    (Function.getSliceFin
      (@Function.splitAt s α (fun _ => a) (d.val + 1))
      ⟨i.val, (s.take (d.val + 1)).prod, s[d]⟩) = fun _ => a := rfl
  simp only [hflat]
  have h_length_slice : (⟨i.val, (s.take (d.val + 1)).prod, s[d]⟩ : Slice).length
    (s.take (d.val + 1)).prod * (s.drop (d.val + 1)).prod = (s.eraseIdx d).prod := by
    simp
    rw [MulLength_MulProdTake.eq.ProdEraseIdx.Lt_Get.GtLength]
    grind
  have hcast {m n : ℕ} (h : m = n) (j : Fin n) :
    cast (congrArg (fun k => Fin k → α) h) (fun _ => a) j = a := by
    cases h
    rfl
  exact hcast h_length_slice j


-- created on 2025-12-01
-- updated on 2027-01-01
