import Lemma.List.EraseIdxInsertIdx.eq.InsertIdxEraseIdx.of.Gt.GtLength
import Lemma.List.GetInsertIdx.eq.Get.of.Gt.GeLength
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.Nat.EqValCast.of.Lt.Eq
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.DataUnsqueeze.eq.Map_FunGetData
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetGetSlice.eq.Get.of.GtGet.GtLength
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
open Nat Bool List Tensor Vector Finset Fin Set


@[path]
private lemma main
-- given
  (h_d : s.length ≥ k)
  (h_k : k > d)
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (X.unsqueeze k).select ⟨d, by grind⟩ ⟨i, by simp [GetInsertIdx.eq.Get.of.Gt.GeLength h_d h_k]⟩ ≃ (X.select ⟨d, by omega⟩ ⟨i, i.isLt⟩).unsqueeze (k - 1) := by
-- proof
  apply SEq.of.SEqDataS.Eq
  ·
    apply EraseIdxInsertIdx.eq.InsertIdxEraseIdx.of.Gt.GtLength (by omega) h_k
  ·
    simp
    rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData]
    apply SEqCast.of.SEq.Eq
    ·
      simp
      rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength]
      grind
    ·
      simp
      conv_rhs => rw [DataUnsqueeze.eq.Map_FunGetData.fin]
      apply SEq.of.All_EqGetS.Eq.fin
      ·
        intro t
        have h_t := t.isLt
        simp [EqGetRange.fin]
        rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData]
        rw [GetCast.eq.Get.of.Eq.fin]
        ·
          simp [List.Vector.length]
          let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
          let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
          rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
          have h_q := q.isLt
          simp at h_q
          have h_r := r.isLt
          simp at h_t
          rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (by grind) (by grind)] at h_t
          rw [EraseIdxInsertIdx.eq.InsertIdxEraseIdx.of.Gt.GtLength (by omega) h_k] at h_t
          rw [ProdInsertIdx.eq.Prod] at h_t
          have h_lt : t < (⟨i, (s.take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod := by
            simp
            rwa [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (by omega) i.isLt]
          let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
          let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
          have h_q' := q'.isLt
          have h_r' := r'.isLt
          rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := q') (j := r')]
          ·
            repeat rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
            repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
            simp [DataUnsqueeze.eq.Map_FunGetData.fin]
            apply congrArg
            rw [Cast.eq.Fin.of.Lt.Eq]
            ·
              simp [EqGetRange.fin]
              simp [DropInsertIdx.eq.InsertIdxDrop.of.Ge.GeLength (show s.length ≥ d + 1 by omega) (show k ≥ d + 1 by omega)] at ⊢ h_q_div h_r_mod
              rw [ProdInsertIdx.eq.Prod] at ⊢ h_q_div h_r_mod
              simp [← h_q_div] at h_q'_div
              simp [← h_r_mod] at h_r'_mod
              simp [h_q'_div, h_r'_mod]
              simp [GetInsertIdx.eq.Get.of.Gt.GeLength h_d h_k]
            ·
              rw [ProdInsertIdx.eq.Prod]
            ·
              simp [EqGetRange.fin]
              simp [DropInsertIdx.eq.InsertIdxDrop.of.Ge.GeLength (show s.length ≥ d + 1 by omega) (show k ≥ d + 1 by omega)] at ⊢ h_r
              rw [ProdInsertIdx.eq.Prod] at ⊢ h_r
              rw [Prod.eq.MulProdS s (d + 1)]
              apply AddMul.lt.Mul.of.Lt.Lt _ h_r
              simp [GetInsertIdx.eq.Get.of.Gt.GeLength h_d h_k]
              simp [ProdTake_Add_1.eq.MulProdTake.GtLength (show d < s.length by omega)]
              apply AddMul.lt.Mul.of.Lt.Lt _ i.isLt
              rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength (by grind) (by grind)] at h_q
              rwa [TakeInsertIdx.eq.Take.of.Ge (show k ≥ d by omega)] at h_q
          ·
            rw [← h_q'r']
            apply EqValCast.of.Lt.Eq _ h_t
            rw [ProdInsertIdx.eq.Prod]
        ·
          simp
          rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength]
          grind
      ·
        simp
        rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength]
        rw [EraseIdxInsertIdx.eq.InsertIdxEraseIdx.of.Gt.GtLength (by omega) h_k]
        grind

@[path]
private lemma ndarray
-- given
  (h_d : s.length ≥ k)
  (h_k : k > d)
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  (X.unsqueeze k).select ⟨d, by grind⟩ ⟨i, by simp [GetInsertIdx.eq.Get.of.Gt.GeLength h_d h_k]⟩ ≃ (X.select ⟨d, by omega⟩ ⟨i, i.isLt⟩).unsqueeze (k - 1) := by
-- proof
  have hshape : (s.insertIdx k 1).eraseIdx d = (s.eraseIdx d).insertIdx (k - 1) 1 :=
    EraseIdxInsertIdx.eq.InsertIdxEraseIdx.of.Gt.GtLength (s := s) (k := k) (d := d) (a := 1) (by omega) h_k
  have hp : ((s.insertIdx k 1).eraseIdx d).prod = ((s.eraseIdx d).insertIdx (k - 1) 1).prod :=
    congrArg List.prod hshape
  apply SEq.of.SEqDataS.Eq.ndarray hshape
  apply SEq.of.All_EqGetS.Eq.fun (h_n := hp)
  intro t
  have hselL := Tensor.DataSelect.as.FlattenGetSliceSplitAtData.ndarray (X.unsqueeze k) (d := ⟨d, by grind⟩) ⟨i, by simp [GetInsertIdx.eq.Get.of.Gt.GeLength h_d h_k]⟩
  have hselR := Tensor.DataSelect.as.FlattenGetSliceSplitAtData.ndarray X (d := ⟨d, by omega⟩) ⟨i, i.isLt⟩
  have hcastFun : ∀ {m p : ℕ} (h : m = p) (v : Fin m → α),
      cast (congrArg (fun n => Fin n → α) h) v = v ∘ Fin.cast h.symm := by
    intro m p h v
    funext j
    simpa only [Function.comp_apply] using GetCast.eq.Get.of.Eq.fun h v j
  have hI : (s.insertIdx k 1).prod = s.prod := ProdInsertIdx.eq.Prod s k
  have hP : ((s.eraseIdx d).insertIdx (k - 1) 1).prod = (s.eraseIdx d).prod := ProdInsertIdx.eq.Prod (s.eraseIdx d) (k - 1)
  have hunsqL : (X.unsqueeze k).data = fun j => X.data (Fin.cast hI j) := by
    rw [Unsqueeze.eq.TensorCast_Data.ndarray, hcastFun hI.symm]
    rfl
  have hunsqR : ((X.select ⟨d, by omega⟩ ⟨i, i.isLt⟩).unsqueeze (k - 1)).data =
      fun j => (X.select ⟨d, by omega⟩ ⟨i, i.isLt⟩).data (Fin.cast hP j) := by
    rw [Unsqueeze.eq.TensorCast_Data.ndarray, hcastFun hP.symm]
    rfl
  simp only [GetElem.fin]
  rw [SEq.cast.comm (V := fun k => Fin k → α) hselL]
  rw [hcastFun hselL.left.symm]
  simp only [Function.comp_apply, hunsqR]
  rw [SEq.cast.comm (V := fun k => Fin k → α) hselR]
  rw [hcastFun hselR.left.symm]
  simp only [Function.comp_apply, hunsqL]
  have flatten_at : ∀ {m n : ℕ} (w : Fin m → Fin n → α) (idx : Fin (m * n))
    (q : Fin m) (r : Fin n) (h : idx.val = q.val * n + r.val),
    Function.flatten w idx = w q r := by
    intro m n w idx q r h
    have h_k : idx = finProdFinEquiv (q, r) := by
      apply Fin.ext
      simp [h, Nat.mul_comm, Nat.add_comm]
    simp [h_k, Function.flatten, Equiv.symm_apply_apply]
  have split_lt : ∀ {S : List ℕ} {dd : ℕ} (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
      ii.val * (S.drop dd).prod + jj.val < S.prod := by
    intro S dd ii jj
    rw [← List.prod_take_mul_prod_drop S dd]
    exact AddMul.lt.Mul ii jj
  have split_apply : ∀ {S : List ℕ} {dd : ℕ} (w : Fin S.prod → α)
    (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
    Function.splitAt w dd ii jj = w ⟨ii.val * (S.drop dd).prod + jj.val, split_lt ii jj⟩ := by
    intro S dd w ii jj
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun w ii jj
  let sI := s.insertIdx k 1
  let slL : Slice := ⟨i.val, (sI.take (d + 1)).prod, sI[d]'(by grind)⟩
  let slR : Slice := ⟨i.val, (s.take (d + 1)).prod, s[d]'(by omega)⟩
  let u : Fin (slL.length (sI.take (d + 1)).prod * (sI.drop (d + 1)).prod) := Fin.cast hselL.left t
  let v : Fin (slR.length (s.take (d + 1)).prod * (s.drop (d + 1)).prod) := Fin.cast hselR.left (Fin.cast hP (Fin.cast hp t))
  change Function.flatten (Function.getSliceFin (Function.splitAt (fun j => X.data (Fin.cast hI j)) (d + 1)) slL) u =
    Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1)) slR) v
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul u.isLt
  let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul v.isLt
  have h_flat_l : Function.flatten (Function.getSliceFin (Function.splitAt (fun j => X.data (Fin.cast hI j)) (d + 1)) slL) u =
      (Function.getSliceFin (Function.splitAt (fun j => X.data (Fin.cast hI j)) (d + 1)) slL) q r := by
    exact flatten_at (w := Function.getSliceFin (Function.splitAt (fun j => X.data (Fin.cast hI j)) (d + 1)) slL) (idx := u) (q := q) (r := r) h_qr
  have h_flat_r : Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1)) slR) v =
      (Function.getSliceFin (Function.splitAt X.data (d + 1)) slR) q' r' := by
    exact flatten_at (w := Function.getSliceFin (Function.splitAt X.data (d + 1)) slR) (idx := v) (q := q') (r := r') h_q'r'
  rw [h_flat_l, h_flat_r]
  have h_dI : d < sI.length := by
    simp only [sI]
    rw [List.length_insertIdx_of_le_length (show k ≤ s.length by omega)]
    omega
  have h_id : sI[d]'(h_dI) = s[d] := by
    simp only [sI]
    exact GetInsertIdx.eq.Get.of.Gt.GeLength h_d h_k 1
  have h_iI : i.val < sI[d]'(h_dI) := by
    simp [h_id]
  have h_dR : d < s.length := by omega
  have h_q_lt_l : q.val < (sI.take (d + 1)).prod / sI[d] := by
    simpa only [List.DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_dI (by omega),
      ← LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_dI h_iI] using q.isLt
  have h_bound_l : q.val * sI[d] + i.val < (sI.take (d + 1)).prod :=
    LtAddMul.of.Lt.Lt_Div.Dvd (Get.dvd.ProdTake.of.GtLength h_dI) h_q_lt_l h_iI
  have h_slice_l : (Function.getSliceFin (Function.splitAt (fun j => X.data (Fin.cast hI j)) (d + 1)) slL) q =
      Function.splitAt (fun j => X.data (Fin.cast hI j)) (d + 1) ⟨q.val * sI[d] + i.val, h_bound_l⟩ := by
    have h := GetGetSlice.eq.Get.of.GtGet.GtLength.fun (s := sI) (d := d) (j := i.val) h_dI h_iI
      (v := Function.splitAt (fun j => X.data (Fin.cast hI j)) (d + 1)) (i := q)
    simp only [GetElem.getElem, slL] at h ⊢
    exact h
  have h_q_lt_r : q'.val < (s.take (d + 1)).prod / s[d] := by
    simpa only [List.DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_dR (by omega),
      ← LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_dR i.isLt] using q'.isLt
  have h_bound_r : q'.val * s[d] + i.val < (s.take (d + 1)).prod :=
    LtAddMul.of.Lt.Lt_Div.Dvd (Get.dvd.ProdTake.of.GtLength h_dR) h_q_lt_r i.isLt
  have h_slice_r : (Function.getSliceFin (Function.splitAt X.data (d + 1)) slR) q' =
      Function.splitAt X.data (d + 1) ⟨q'.val * s[d] + i.val, h_bound_r⟩ := by
    have h := GetGetSlice.eq.Get.of.GtGet.GtLength.fun (s := s) (d := d) (j := i.val) h_dR i.isLt
      (v := Function.splitAt X.data (d + 1)) (i := q')
    simp only [GetElem.getElem, slR] at h ⊢
    exact h
  rw [h_slice_l, h_slice_r]
  rw [split_apply, split_apply]
  apply congrArg X.data
  apply Fin.ext
  simp only [Fin.val_cast]
  have hu : u.val = t.val := by simp [u]
  have hv : v.val = t.val := by simp [v]
  have h_drop_eq : sI.drop (d + 1) = (s.drop (d + 1)).insertIdx (k - (d + 1)) 1 := by
    simp only [sI]
    exact DropInsertIdx.eq.InsertIdxDrop.of.Ge.GeLength (show s.length ≥ d + 1 by omega) (show k ≥ d + 1 by omega) 1
  have h_drop_prod : (sI.drop (d + 1)).prod = (s.drop (d + 1)).prod := by
    rw [h_drop_eq, ProdInsertIdx.eq.Prod]
  let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
  let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
  have hq_val : q.val = q'.val := by
    rw [h_q_div, h_q'_div, hu, hv]
    exact congrArg (fun x => t.val / x) h_drop_prod
  have hr_val : r.val = r'.val := by
    rw [h_r_mod, h_r'_mod, hu, hv]
    exact congrArg (fun x => t.val % x) h_drop_prod
  rw [hq_val, hr_val, h_id, h_drop_prod]


-- created on 2025-11-26
-- updated on 2026-12-29
