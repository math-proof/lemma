import Lemma.Tensor.Select.eq.OfVectorMapToVector.of.GtLength
import Lemma.Vector.Get.of.Eq.Lt
import Lemma.Tensor.DataGet.as.GetSplitAtData.of.GtLength_0
import Lemma.Tensor.DataCast.as.Data.of.Eq
import Lemma.Tensor.Select_0.as.Get.of.GtGet_0.GtLength_0
import Lemma.Tensor.LengthGet.eq.Get_0.of.GtGet_0.GtLength_1
import Lemma.Tensor.LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0
import Lemma.Vector.MapMap.eq.Map_Comp
open List Tensor Vector Bool


/--
attribute generated:
- [path](?lemma=Tensor.GetSelect_1.as.Get.of.Lt.GtGet_0.GtLength_0)
- [cast](?lemma=Tensor.GetSelect_1.eq.Cast_Get.of.Lt.GtGet_0.GtLength_0)
-/
@[path, cast]
private lemma main
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (h_j : j < n)
  (X : Tensor α (n :: s)) :
-- imply
  (X.select ⟨1, by grind⟩ ⟨i, by grind⟩).get ⟨j, by rw [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0 (by omega) (by simpa using h_s) (by simpa using h_i)]; simpa using h_j⟩ ≃ (X.get ⟨j, by simpa [Length.eq.Get_0.of.GtLength_0]⟩).get ⟨i, by rwa [LengthGet.eq.Get_0.of.GtGet_0.GtLength_1 (by grind) (by grind)]⟩ := by
-- proof
  unfold Tensor.get toVector
  simp only [GetElem.getElem]
  repeat rw [GetCast.eq.Get.of.Eq.fin (by apply ProdTake_1.eq.HeadD_1)]
  repeat rw [GetMap.eq.UFnGet.of.Lt.fin]
  apply SEq.of.SEqDataS.Eq <;>
    simp
  apply SEq_Cast.of.SEq.Eq
  ·
    simp
  ·
    simp only [GetElem.getElem]
    erw [GetSplitAt_1.eq.GetUnflatten.of.Lt.fin h_j]
    erw [Select.eq.OfVectorMapToVector.of.GtLength (by grind) (i := ⟨i, by grind⟩)]
    simp [DataOfVector.eq.FlattenMapData]
    erw [MapMap.eq.Map_Comp]
    erw [EqUnflattenFlatten]
    erw [GetMap.eq.UFnGet.fin]
    apply SEqCast.of.SEq.Eq (by simp)
    conv_lhs => simp
    erw [Select_0.eq.Cast_Get.of.GtGet_0.GtLength_0]
    rw [DataCast.eq.Cast_Data.of.Eq (by simp)]
    apply SEqCast.of.SEq.Eq
    ·
      simp
    ·
      erw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (by grind) (X.toVector.get ⟨j, by grind⟩) ⟨i, by grind⟩]
      apply SEqCast.of.SEq.Eq
      ·
        simp
      ·
        apply SEq.of.Eq
        apply Get.of.Eq.Lt
        congr
        simp
        erw [GetToVector.eq.Get.fin (i := ⟨j, by simpa [Length.eq.Get_0.of.Ne_Nil]⟩)]
        rw [GetVal.eq.Get.of.Lt (by grind)]
        apply Eq.of.EqDataS
        rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (i := ⟨j, by grind⟩) (by simp)]
        apply EqCast.of.SEq
        apply SEq.of.Eq
        simp [GetElem.getElem]

@[path, cast]
private lemma ndarray
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (h_j : j < n)
  (X : NDArray α (n :: s)) :
-- imply
  (X.select ⟨1, by grind⟩ ⟨i, by grind⟩).get ⟨j, by rw [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0.ndarray (by omega) (by simp; omega) (by simpa using h_i)]; simpa using h_j⟩ ≃ (X.get ⟨j, by simpa [Length.eq.Get_0.of.GtLength_0.ndarray]⟩).get ⟨i, by rwa [LengthGet.eq.Get_0.of.GtGet_0.GtLength_1.ndarray (by grind) (by grind)]⟩ := by
-- proof
  cases s with
  | nil => simp at h_s
  | cons a rest =>
    simp only [List.tail_cons]
    have h_i_a : i < a := by simpa using h_i
    let Y : NDArray α (n :: rest) := X.select ⟨1, by grind⟩ ⟨i, by grind⟩
    have hYlen : Y.length = n := by simp [NDArray.length]
    let Z : NDArray α rest := Y.get ⟨j, by rwa [hYlen]⟩
    let W : NDArray α (a :: rest) := X.get ⟨j, by simpa [Length.eq.Get_0.of.GtLength_0.ndarray]⟩
    let Z2 : NDArray α rest := W.get ⟨i, by rwa [show W.length = a by simp [NDArray.length]]⟩
    change Z ≃ Z2
    apply SEq.of.SEqDataS.Eq.ndarray (by simp)
    apply SEq.of.All_EqGetS.Eq.fun (h_n := by simp)
    intro t
    simp only [GetElem.fin]
    have h_idx1 : j * rest.prod + t.val < (n :: rest).prod := by
      simp only [List.prod_cons]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_right rest.prod (Nat.succ_le_of_lt h_j))
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left t.isLt _
    have h_idx2 : j * (a :: rest).prod + (i * rest.prod + t.val) < (n :: a :: rest).prod := by
      simp only [List.prod_cons]
      have h_i1 : i * rest.prod + t.val < (i + 1) * rest.prod := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left t.isLt _
      have h_i2 : (i + 1) * rest.prod ≤ a * rest.prod :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h_i_a)
      have h_it : i * rest.prod + t.val < (a :: rest).prod := by
        simpa [List.prod_cons] using lt_of_lt_of_le h_i1 h_i2
      have h_j1 : j * (a :: rest).prod + (i * rest.prod + t.val) < (j + 1) * (a :: rest).prod := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left h_it _
      have h_j2 : (j + 1) * (a :: rest).prod ≤ n * (a :: rest).prod :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h_j)
      simpa [List.prod_cons] using lt_of_lt_of_le h_j1 h_j2
    have h_prod : ((n :: a :: rest).eraseIdx 1).prod = (n :: rest).prod := rfl
    let idx1 : Fin ((n :: a :: rest).eraseIdx 1).prod := Fin.cast h_prod.symm ⟨j * rest.prod + t.val, h_idx1⟩
    change Y.data idx1 = X.data ⟨j * (a :: rest).prod + (i * rest.prod + t.val), h_idx2⟩
    simp only [Y, NDArray.select, Fin.val_mk]
    let sl : Slice := ⟨i, ((n :: a :: rest).take (1 + 1)).prod, (n :: a :: rest).get ⟨1, by grind⟩⟩
    have h_sl : sl.length ((n :: a :: rest).take (1 + 1)).prod = n := by
      have h := LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp (s := n :: a :: rest) (d := 1) (i := i) (by simp) (by simpa using h_i)
      rwa [show ((n :: a :: rest).take 1).prod = n by simp] at h
    have h_shape : sl.length ((n :: a :: rest).take (1 + 1)).prod * ((n :: a :: rest).drop (1 + 1)).prod = ((n :: a :: rest).eraseIdx 1).prod := by
      rw [h_sl]
      simp
    rw [GetCast.eq.Get.of.Eq.fun (h := h_shape)]
    have flatten_at : ∀ {m k : ℕ} (v : Fin m → Fin k → α) (idx : Fin (m * k))
      (q : Fin m) (r : Fin k) (h : idx.val = q.val * k + r.val),
      Function.flatten v idx = v q r := by
      intro m k v idx q r h
      have h_k : idx = finProdFinEquiv (q, r) := by
        apply Fin.ext
        simp [h, Nat.mul_comm, Nat.add_comm]
      simp [h_k, Function.flatten, Equiv.symm_apply_apply]
    let q : Fin (sl.length ((n :: a :: rest).take (1 + 1)).prod) := ⟨j, by rwa [h_sl]⟩
    let r : Fin ((n :: a :: rest).drop (1 + 1)).prod := t
    have h_t : (Fin.cast h_shape.symm idx1).val =
        q.val * ((n :: a :: rest).drop (1 + 1)).prod + r.val := by
      simp only [q, r, idx1]
      rw [Fin.val_cast, Fin.val_cast]
      simp only [List.drop_succ_cons, List.drop_zero]
    rw [flatten_at _ (Fin.cast h_shape.symm idx1) q r h_t]
    have h_gs := GetGetSlice.eq.Get.of.GtGet.GtLength.fun (s := n :: a :: rest) (d := 1) (j := i)
      (by simp) (by simpa using h_i) (v := Function.splitAt X.data (1 + 1)) (i := q)
    simp only [GetElem.getElem] at h_gs
    change Function.getSliceFin (Function.splitAt X.data (1 + 1)) sl q r = _
    rw [h_gs]
    simp only [Function.splitAt, q, r]
    apply congrArg X.data
    apply Fin.ext
    simp only [List.prod_cons, List.drop_succ_cons, List.drop_zero, List.get_cons_succ]
    simp
    ring


-- created on 2025-11-01
-- updated on 2026-12-20
