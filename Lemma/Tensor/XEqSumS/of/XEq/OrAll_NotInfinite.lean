import Lemma.Hyperreal.XEqSumS.of.All_XEq.OrAll_NotInfinite
import Lemma.List.AddMul_ProdDrop.lt.Prod
import Lemma.Tensor.DataCast.eq.Cast_Data.of.Eq
import Lemma.Tensor.DataSum.eq.Sum_DataSelect
import Lemma.Tensor.Ge_0.is.All_Le0GetData
import Lemma.Tensor.Le_0.is.All_Ge0GetData
import Lemma.Tensor.SEqSum.of.LeLength
import Lemma.Tensor.XEq.is.XEqDataS
import Lemma.Vector.XEq.is.All_XEqGetS
import Lemma.Vector.GetSum.eq.Sum_Get
open Hyperreal Tensor Fin Vector List Nat


private lemma select_flat_idx_lt
  {s : List ℕ} {i : ℕ}
-- given
  (h_i : i < s.length)
  (k : Fin s[i])
  {q : Fin ((⟨↑↑k, ↑(s.take (i + 1)).prod, ↑s[i]⟩ : Slice).length (s.take (i + 1)).prod)}
  {r : Fin (s.drop (i + 1)).prod} :
-- imply
  (q * s[i] + k) * (s.drop (i + 1)).prod + r < s.prod := by
-- proof
  have h_length_slice := LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_i k.isLt
  have h_q := q.isLt
  have h_q_lt : q < (s.take i).prod := by rwa [← h_length_slice]
  have h_div := DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_i (by grind)
  have h_dvd := Get.dvd.ProdTake.of.GtLength h_i
  have h_idx : q * s[i] + k < (s.take (i + 1)).prod :=
    LtAddMul.of.Lt.Lt_Div.Dvd h_dvd (by rwa [h_div]) k.isLt
  simpa using AddMul_ProdDrop.lt.Prod (d := i + 1) ⟨q * s[i] + k, h_idx⟩ r

private lemma select_data_get
  {s : List ℕ} {i : ℕ}
-- given
  (h_i : i < s.length)
  (A : Tensor ℝ* s)
  (k : Fin s[i])
  (j : Fin (s.eraseIdx i).prod)
  {q : Fin ((⟨↑↑k, ↑(s.take (i + 1)).prod, ↑s[i]⟩ : Slice).length (s.take (i + 1)).prod)}
  {r : Fin (s.drop (i + 1)).prod}
  (h_qr : ↑j = ↑q * (s.drop (i + 1)).prod + ↑r) :
-- imply
  (A.select ⟨i, h_i⟩ k).data.get j =
    A.data.get ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩ := by
-- proof
  simp only [Tensor.select, GetElem.getElem]
  have hlen := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h_i k.isLt
  rw [GetCast.eq.Get.of.Eq.fin hlen]
  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
  erw [GetGetSlice.eq.Get.of.GtGet.GtLength h_i k.isLt]
  rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
  simp

private lemma ndarray_select_data_get
  {s : List ℕ} {i : ℕ}
  {h_i : i < s.length}
  {k : Fin s[i]}
  {q : Fin ((⟨↑↑k, ↑(s.take (i + 1)).prod, ↑s[i]⟩ : Slice).length (s.take (i + 1)).prod)}
  {r : Fin (s.drop (i + 1)).prod}
  {j : Fin (s.eraseIdx i).prod}
-- given
  (A : NDArray ℝ* s)
  (h_qr : ↑j = ↑q * (s.drop (i + 1)).prod + ↑r) :
-- imply
  (A.select ⟨i, h_i⟩ k).data j =
    A.data ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩ := by
-- proof
  unfold NDArray.select
  let hlen := List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h_i k.isLt
  let F := Function.flatten (Function.getSliceFin (Function.splitAt A.data (i + 1))
    ⟨k, (s.take (i + 1)).prod, s[i]⟩)
  change (cast (congrArg (fun n => Fin n → ℝ*) hlen) F) j = _
  rw [Vector.GetCast.eq.Get.of.Eq.fun hlen]
  let t := Fin.cast hlen.symm j
  change F t = _
  have h_t : (t : ℕ) = (q : ℕ) * (s.drop (i + 1)).prod + (r : ℕ) := by
    simpa [t] using h_qr
  dsimp [F]
  change (Function.flatten (Function.getSliceFin (Function.splitAt A.data (i + 1))
    ⟨↑↑k, ↑(s.take (i + 1)).prod, ↑s[i]⟩))[(t : ℕ)] = _
  rw [Vector.GetFlatten.eq.Get.of.Eq_AddMul.fun h_t]
  rw [Vector.GetGetSlice.eq.Get.of.GtGet.GtLength.fun h_i k.isLt]
  have h_length_slice := LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_i k.isLt
  have h_q := q.isLt
  have h_q_lt : q < (s.take i).prod := by rwa [← h_length_slice]
  have h_div := DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_i (by grind)
  have h_dvd := Get.dvd.ProdTake.of.GtLength h_i
  have h_idx : q * s[i] + k < (s.take (i + 1)).prod :=
    LtAddMul.of.Lt.Lt_Div.Dvd h_dvd (by rwa [h_div]) k.isLt
  let q' : Fin (s.take (i + 1)).prod := ⟨(q : ℕ) * s[i] + (k : ℕ), h_idx⟩
  change (Function.splitAt A.data (i + 1))[q'][r] = _
  rw [Vector.GetSplitAt.eq.Get_AddMul_ProdDrop.fun]
  simp [q', GetElem.fin_apply]

@[path]
private lemma main
  {A B : Tensor ℝ* s}
-- given
  (h_or :
    (∀ k : Fin s.prod, ¬(B.data[k] → ∞)) ∨
    (B ≥ 0) ∨
    (B ≤ 0))
  (h_xeq : A ≈ B)
  (i : ℕ) :
-- imply
  A.sum i ≈ B.sum i := by
-- proof
  if h : s.length ≤ i then
    have hs := EqEraseIdx.of.LeLength h
    rw [XEq.is.XEqDataS, Sum.eq.Cast.of.LeLength h]
    conv_rhs => rw [Sum.eq.Cast.of.LeLength h]
    rw [DataCast.eq.Cast_Data.of.Eq hs.symm A, DataCast.eq.Cast_Data.of.Eq hs.symm B]
    apply Vector.XEq.of.All_XEqGetS.fin
    intro t
    rw [GetCast.eq.Get.of.Eq.fin (by grind)]
    rw [GetCast.eq.Get.of.Eq.fin (by grind)]
    apply Vector.All_XEqGetS.of.XEq.fin (XEqDataS.of.XEq h_xeq) ⟨t, by grind⟩
  else
    have h_i : i < s.length := Nat.lt_of_not_ge h
    have h_xeq_data := XEqDataS.of.XEq h_xeq
    rw [XEq.is.XEqDataS]
    rw [DataSum.eq.Sum_DataSelect A ⟨i, h_i⟩, DataSum.eq.Sum_DataSelect B ⟨i, h_i⟩]
    refine Vector.XEq.of.All_XEqGetS.fin ?_
    intro j
    conv_lhs => rw [GetSum.eq.Sum_Get.fin (s := Finset.univ) (x := fun k => (A.select ⟨i, h_i⟩ k).data) j]
    conv_rhs => rw [GetSum.eq.Sum_Get.fin (s := Finset.univ) (x := fun k => (B.select ⟨i, h_i⟩ k).data) j]
    apply XEqSumS.of.All_XEq.OrAll_NotInfinite
    ·
      refine Or.elim h_or ?_ ?_
      ·
        intro h_fin
        apply Or.inl
        intro k h_inf
        have hlen := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h_i k.isLt
        have hj := Nat.lt_of_lt_of_eq j.isLt hlen.symm
        obtain ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul hj
        exact h_fin ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩
          ((select_data_get h_i B k j h_qr).symm ▸ h_inf)
      ·
        intro h_ge_le
        refine Or.elim h_ge_le ?_ ?_
        ·
          intro h_ge
          have h_ge_data := All_Le0GetData.of.Ge_0 h_ge
          apply Or.inr
          apply Or.inl
          intro k
          have hlen := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h_i k.isLt
          have hj := Nat.lt_of_lt_of_eq j.isLt hlen.symm
          obtain ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul hj
          refine ge_iff_le.mpr ?_
          exact select_data_get h_i B k j h_qr ▸ h_ge_data
            ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩
        ·
          intro h_le
          have h_le_data := All_Ge0GetData.of.Le_0 h_le
          apply Or.inr
          apply Or.inr
          intro k
          have hlen := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h_i k.isLt
          have hj := Nat.lt_of_lt_of_eq j.isLt hlen.symm
          obtain ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul hj
          exact select_data_get h_i B k j h_qr ▸ h_le_data
            ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩
    ·
      intro k
      have hlen := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h_i k.isLt
      have hj := Nat.lt_of_lt_of_eq j.isLt hlen.symm
      obtain ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul hj
      have hA := select_data_get h_i A k j h_qr
      have hB := select_data_get h_i B k j h_qr
      calc
        _ = A.data.get ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩ := hA
        _ ≈ B.data.get ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩ := All_XEqGetS.of.XEq h_xeq_data ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩
        _ = (B.select ⟨i, h_i⟩ k).data.get j := hB.symm

@[path]
private lemma ndarray
  {A B : NDArray ℝ* s}
-- given
  (h_or :
    (∀ k : Fin s.prod, ¬(B.data k → ∞)) ∨
    (B ≥ 0) ∨
    (B ≤ 0))
  (h_xeq : A ≈ B)
  (i : ℕ) :
-- imply
  A.sum i ≈ B.sum i := by
-- proof
  if h : s.length ≤ i then
    have hs := EqEraseIdx.of.LeLength h
    rw [XEq.is.XEqDataS.ndarray]
    apply Vector.XEq.of.All_XEqGetS.fun
    intro t
    have hA : Function.SEq (A.sum i).data A.data :=
      Tensor.SEqDataS.of.SEq.Eq.ndarray hs (Tensor.SEqSum.of.LeLength.ndarray h A)
    have hB : Function.SEq (B.sum i).data B.data :=
      Tensor.SEqDataS.of.SEq.Eq.ndarray hs (Tensor.SEqSum.of.LeLength.ndarray h B)
    rw [Vector.All_EqGetS.of.SEq.fun hA t]
    rw [Vector.All_EqGetS.of.SEq.fun hB t]
    apply Vector.All_XEqGetS.of.XEq.fun (Tensor.XEqDataS.of.XEq.ndarray h_xeq)
      (Fin.cast (congrArg List.prod hs) t)
  else
    have h_i : i < s.length := Nat.lt_of_not_ge h
    have h_xeq_data := Tensor.XEqDataS.of.XEq.ndarray h_xeq
    rw [XEq.is.XEqDataS.ndarray]
    rw [Tensor.DataSum.eq.Sum_DataSelect.ndarray A ⟨i, h_i⟩,
      Tensor.DataSum.eq.Sum_DataSelect.ndarray B ⟨i, h_i⟩]
    apply Vector.XEq.of.All_XEqGetS.fun
    intro j
    conv_lhs => rw [Vector.GetSum.eq.Sum_Get.fun (s := Finset.univ)
      (x := fun k => (A.select ⟨i, h_i⟩ k).data) j]
    conv_rhs => rw [Vector.GetSum.eq.Sum_Get.fun (s := Finset.univ)
      (x := fun k => (B.select ⟨i, h_i⟩ k).data) j]
    apply XEqSumS.of.All_XEq.OrAll_NotInfinite
    ·
      refine Or.elim h_or ?_ ?_
      ·
        intro h_fin
        apply Or.inl
        intro k h_inf
        have hlen := List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h_i k.isLt
        have hj := Nat.lt_of_lt_of_eq j.isLt hlen.symm
        obtain ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul hj
        change ArchimedeanClass.mk ((B.select ⟨i, h_i⟩ k).data j) < 0 at h_inf
        apply h_fin ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩
        rwa [ndarray_select_data_get (h_i := h_i) (k := k) B h_qr] at h_inf
      ·
        intro h_ge_le
        refine Or.elim h_ge_le ?_ ?_
        ·
          intro h_ge
          have h_ge_data := Tensor.All_Le0GetData.of.Ge_0.ndarray h_ge
          apply Or.inr
          apply Or.inl
          intro k
          have hlen := List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h_i k.isLt
          have hj := Nat.lt_of_lt_of_eq j.isLt hlen.symm
          obtain ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul hj
          refine ge_iff_le.mpr ?_
          change 0 ≤ (B.select ⟨i, h_i⟩ k).data j
          simpa [ndarray_select_data_get (h_i := h_i) (k := k) B h_qr] using
            h_ge_data ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩
        ·
          intro h_le
          have h_le_data := Tensor.All_Ge0GetData.of.Le_0.ndarray h_le
          apply Or.inr
          apply Or.inr
          intro k
          have hlen := List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h_i k.isLt
          have hj := Nat.lt_of_lt_of_eq j.isLt hlen.symm
          obtain ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul hj
          change (B.select ⟨i, h_i⟩ k).data j ≤ 0
          simpa [ndarray_select_data_get (h_i := h_i) (k := k) B h_qr] using
            h_le_data ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩
    ·
      intro k
      have hlen := List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h_i k.isLt
      have hj := Nat.lt_of_lt_of_eq j.isLt hlen.symm
      obtain ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul hj
      have hA := ndarray_select_data_get (h_i := h_i) (k := k) A h_qr
      have hB := ndarray_select_data_get (h_i := h_i) (k := k) B h_qr
      calc
        _ = A.data ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩ := hA
        _ ≈ B.data ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩ :=
          Vector.All_XEqGetS.of.XEq.fun h_xeq_data
            ⟨(q * s[i] + k) * (s.drop (i + 1)).prod + r, select_flat_idx_lt h_i k⟩
        _ = (B.select ⟨i, h_i⟩ k).data j := hB.symm


-- created on 2026-07-26
-- updated on 2026-12-28
