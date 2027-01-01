import Instance.Div.Tensor
import Lemma.Bool.SEq.is.EqCast.of.Eq
import Lemma.List.MulLength_MulProdTake.eq.ProdEraseIdx.Lt_Get.GtLength
import Lemma.Nat.Any_Eq_AddMul
import Lemma.Nat.Ne_0
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetDiv.eq.DivGetS
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetGetSlice.eq.Get.of.GtGet.GtLength
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Bool List Nat Tensor Vector Fin


@[path]
private lemma main
  [Div α]
  {d : Fin s.length}
-- given
  (A B : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (A / B).select d i = A.select d i / B.select d i := by
-- proof
  simp [HDiv.hDiv]
  apply Eq.of.EqDataS
  rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
  have h_length_slice := MulLength_MulProdTake.eq.ProdEraseIdx.Lt_Get.GtLength (s := s) (i := i) (d := d) (by simp) (by simp)
  apply EqCast.of.SEq.Eq (by simp [h_length_slice])
  simp [Div.div]
  apply SEq.of.All_EqGetS.Eq.fin (by simp [h_length_slice])
  intro t
  have h_t := t.isLt
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
  have h_q := q.isLt
  simp at h_q
  rw [LengthSlice_Mul.eq.ProdTake.of.GtGet.GtLength d.isLt i.isLt] at h_q
  rw [ProdTake.eq.DivProdTake.of.Ne_0.GtLength d.isLt (Ne_0 i)] at h_q
  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
  rw [GetGetSlice.eq.Get.of.GtGet.GtLength d.isLt i.isLt]
  rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
  repeat rw [GetDiv.eq.DivGetS.fin]
  rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
  conv_rhs =>
    arg 2
    rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
  repeat rw [GetCast.eq.Get.of.Eq.fin (by simp [h_length_slice])]
  simp
  repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
  repeat rw [GetGetSlice.eq.Get.of.GtGet.GtLength d.isLt i.isLt]
  repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]

@[path]
private lemma ndarray
  [Div α]
  {d : Fin s.length}
-- given
  (A B : NDArray α s)
  (i : Fin s[d]) :
-- imply
  (A / B).select d i = A.select d i / B.select d i := by
-- proof
  have h_length_slice := MulLength_MulProdTake.eq.ProdEraseIdx.Lt_Get.GtLength (s := s) (i := i) (d := d) (by simp) (by simp)
  apply congrArg NDArray.mk
  funext j
  simp only [NDArray.select]
  have hcast {m n : ℕ} (h : m = n) (a b : Fin m → α) (j : Fin n) :
    cast (congrArg (fun k => Fin k → α) h) (a / b) j =
      cast (congrArg (fun k => Fin k → α) h) a j /
      cast (congrArg (fun k => Fin k → α) h) b j := by
    cases h
    rfl
  rw [← hcast _ _ _ j]
  rfl
  simp [h_length_slice]


-- created on 2025-11-17
-- updated on 2026-12-29
