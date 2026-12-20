import Lemma.Nat.ModEq.of.EqMod
import Lemma.Nat.ModEq.of.AddMul
import Lemma.Nat.ModEq.of.EqAddMul
import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.DropEraseIdx.eq.Drop.of.Le
import Lemma.List.EraseIdxSet.eq.SetEraseIdx.of.Gt
import Lemma.List.GetSet.eq.Get.of.Gt.GtLength
import Lemma.List.AddMul_ProdDrop.lt.Prod.of.Lt_ProdTake.Lt_ProdDrop
import Lemma.List.ProdDrop.eq.MulProdSDrop.of.Le
import Lemma.List.ProdDropSet.eq.MulProdDropTake.of.Ge.GtLength
import Lemma.List.TakeSet.eq.Take.of.Ge
import Lemma.Nat.DivDiv.eq.Div_Mul
import Lemma.Nat.DivMod.eq.Zero
import Lemma.Nat.DivMod_Mul.eq.ModDiv
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Nat.Mod_Mul.eq.AddMul_Mod.of.Ne_0
import Lemma.Tensor.DataResize.as.FlattenMapSplitAtData
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetGetSlice.eq.Get.of.GtGet.GtLength
import Lemma.Vector.GetResize.eq.Ite_Get_Mod
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Bool Fin List Nat Tensor Vector Set


/--
attribute generated:
- [path](?lemma=Tensor.SelectResize.as.ResizeSelect.of.Gt.GtLength)
- [cast](?lemma=Tensor.SelectResize.eq.Cast_ResizeSelect.of.Gt.GtLength)
-/
@[path, cast]
private lemma main
  [Zero α]
-- given
  (h_k : s.length > k)
  (h_d : k > d)
  (X : Tensor α s)
  (i : Fin s[d])
  (n : ℕ) :
-- imply
  (X.resize ⟨k, h_k⟩ n).select ⟨d, by grind⟩ ⟨i, by grind⟩ ≃ (X.select ⟨d, by grind⟩ i).resize ⟨k - 1, by grind⟩ n := by
-- proof
  apply SEq.of.SEqDataS.Eq
  ·
    simp
    rw [EraseIdxSet.eq.SetEraseIdx.of.Gt h_d]
  ·
    rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData]
    conv_rhs => rw [DataResize.eq.Cast_FlattenMapSplitAtData]
    have h_length_slice := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (s := s.set k n) (d := d) (i := i) (by grind) (by grind)
    simp at h_length_slice
    have h_prod_set := ProdSet.eq.MulProd_Mul_Prod.of.GtLength (s := s.eraseIdx d) (i := k - 1) (by grind) n
    have h_d_length : d < s.length := by omega
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp [← h_length_slice]
    ·
      simp [h_prod_set]
    ·
      simp [List.Vector.length]
      apply SEq.of.All_EqGetS.Eq.fin
      ·
        intro t
        have h_t := t.isLt
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
        have h_q := q.isLt
        have h_r := r.isLt
        have := LengthSlice.eq.ProdTake.of.GtGet.GtLength (i := i) (d := d) (s := s.set k n) (by grind) (by grind)
        simp at this
        simp [this] at h_q
        simp [h_length_slice] at h_t
        rw [EraseIdxSet.eq.SetEraseIdx.of.Gt h_d] at h_t
        rw [h_prod_set] at h_t
        let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_t
        let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
        repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
        simp
        rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
        repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
        simp [GetSet.eq.Get.of.Gt.GtLength h_d_length h_d]
        simp [DataSelect.eq.Cast_FlattenGetSliceSplitAtData]
        simp [DataResize.eq.Cast_FlattenMapSplitAtData]
        have h_length_slice := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (s := s) (d := d) (i := i) (by grind) (by grind)
        rw [GetCast.eq.Get.of.Eq.fin (by simp [ProdSet.eq.MulProd_Mul_Prod.of.GtLength h_k])]
        simp [List.Vector.length]
        have h_lt : (↑q * s[d] + i) * ((s.set k n).drop (d + 1)).prod + ↑r < (s.take k).prod * (n * (s.drop (k + 1)).prod) := by
          have h_prod_take' : ((s.set k n).take (d + 1)).prod = (s.take (d + 1)).prod := by
            simp [TakeSet.eq.Take.of.Ge (show k ≥ d + 1 by omega) n, ProdTake.eq.MulProdTake.of.GtLength h_d_length]
          have h_row₀ : (↑q * s[d] + ↑i) < (s.take (d + 1)).prod := by
            rw [ProdTake.eq.MulProdTake.of.GtLength h_d_length]
            apply AddMul.lt.Mul.of.Lt.Lt _ i.isLt
            rwa [← TakeSet.eq.Take.of.Ge (show k ≥ d by omega) n]
          have h_row : (↑q * s[d] + ↑i) < ((s.set k n).take (d + 1)).prod := Nat.lt_of_lt_of_eq h_row₀ h_prod_take'.symm
          have h_lt₀ := AddMul_ProdDrop.lt.Prod.of.Lt_ProdTake.Lt_ProdDrop (s := s.set k n) (d := d + 1) h_row h_r
          rwa [← ProdSet.eq.MulProd_Mul_Prod.of.GtLength (by omega) n]
        let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
        let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
        rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
        simp [GetResize.eq.Ite_Get_Mod.fin]
        simp only [DropEraseIdx.eq.Drop.of.Le (show d ≤ k by omega), show k - 1 + 1 = k by omega] at h_rₐ_mod h_r'_mod
        rw [MulAdd.eq.AddMulS] at h_qₐrₐ
        simp [ProdDropSet.eq.MulProdDropTake.of.Ge.GtLength h_k (show k ≥ d + 1 by omega) n] at h_qₐrₐ h_qr
        rw [MulMul.eq.Mul_Mul (b := n), Mul_Mul.eq.MulMul] at h_qₐrₐ h_qr
        rw [Mul_Mul.eq.MulMul (a := i.val), AddMulS.eq.MulAdd] at h_qₐrₐ
        have h_mod_r := ModEq.of.AddMul h_qₐrₐ
        have h_mod_t := ModEq.of.Eq_AddMul h_qr
        have h_mod_rₐ := ModEq.of.Eq_Mod h_rₐ_mod
        have h_mod := (h_mod_t.trans h_mod_r).trans h_mod_rₐ
        simp [ModEq] at h_mod
        split_ifs with h_rₐ? h_r'? h_s_d h_r' h_s_d
        ·
          omega
        ·
          simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          rw [GetCast.eq.Get.of.Eq.fin (by simp; grind)]
          have h_lt : ↑q' * ((s.eraseIdx d).drop (k - 1)).prod + ↑r' % ((s.eraseIdx d).drop (k - 1)).prod < (⟨↑↑i, ↑(s.take (d + 1)).prod, ↑s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod := by
            simp [h_length_slice]
            rw [Prod.eq.MulProdS (s.eraseIdx d) (k - 1)]
            apply AddMul.lt.Mul.of.Lt.Lt q'.isLt
            apply LtMod.of.Gt_0
            grind
          let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
          let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
          erw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₕrₕ]
          erw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
          erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          apply congrArg
          simp
          simp [EqAddSub.of.Ge (show k ≥ 1 by omega)] at h_r'_mod h_q'_div h_qₕ_div h_rₕ_mod
          simp [DropEraseIdx.eq.Drop.of.Le (show d ≤ k - 1 by omega)] at h_qₕ_div h_rₕ_mod h_q'_div
          simp [ProdDrop.eq.MulProdSDrop.of.Le (show d + 1 ≤ k by omega) s] at *
          simp [Div_Mul.eq.DivDiv.comm] at h_qₕ_div
          conv_rhs => rw [MulProdSDrop.eq.ProdDrop.of.Le (show d + 1 ≤ k by omega)]
          rw [MulAdd.eq.AddMulS]
          simp [EqAddSub.of.Ge (show k ≥ 1 by omega)] at h_qₕ_div h_rₕ_mod
          rw [DropEraseIdx.eq.Drop.of.Le (show d ≤ k by omega)] at h_q'_div
          rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₕ_div
          simp only [DivMod.eq.Zero] at h_qₕ_div
          simp at h_qₕ_div
          rw [Mod_Mul.eq.AddMul_Mod.of.Ne_0 (by grind)] at h_rₕ_mod
          rw [MulMul.eq.Mul_Mul]
          rw [Mul_ProdDrop_Add_1.eq.ProdDrop.of.GtLength (by grind)]
          simp [ProdDropSet.eq.MulProdDropTake.of.Ge.GtLength h_k (show k ≥ d + 1 by omega) n] at h_qₐ_div h_rₐ_mod h_q_div h_r_mod
          simp [h_qₐ_div, h_rₐ_mod]
          rw [AddAdd.comm]
          rw [MulMul.eq.Mul_Mul (b := n)]
          rw [Mul_Mul.eq.MulMul]
          simp
          rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
          rw [MulAdd.eq.AddMulS]
          rw [MulMul.eq.Mul_Mul]
          rw [MulProdSDrop.eq.ProdDrop.of.Le (by omega)]
          rw [MulAdd.eq.AddMulS]
          conv_lhs =>
            arg 1
            rw [AddAdd.comm]
          rw [AddAdd.comm]
          congr 1
          simp [h_q_div, h_r_mod, h_q'_div, h_r'_mod, h_qₕ_div, h_rₕ_mod]
          rw [MulMul.rotate (b := n)]
          rw [ModMod_Mul.eq.Mod.left]
          rw [DivMod_Mul.eq.ModDiv]
          rw [MulMul.eq.Mul_Mul]
          rw [Mul_ProdDrop_Add_1.eq.ProdDrop.of.GtLength h_d_length]
          rw [DivDiv.eq.Div_Mul]
          ring_nf
        ·
          simp only [DropEraseIdx.eq.Drop.of.Le (show d ≤ k - 1 by omega), DropEraseIdx.eq.Drop.of.Le (show d ≤ k by omega), show k - 1 + 1 = k by omega] at h_rₐ? h_r'?
          omega
        ·
          omega
        ·
          simp only [DropEraseIdx.eq.Drop.of.Le (show d ≤ k - 1 by omega), DropEraseIdx.eq.Drop.of.Le (show d ≤ k by omega), show k - 1 + 1 = k by omega] at h_rₐ? h_r'
          omega
        ·
          rfl
      ·
        simp
        rw [h_length_slice]
        rw [EraseIdxSet.eq.SetEraseIdx.of.Gt h_d]
        rw [h_prod_set]

@[path, cast]
private lemma ndarray
  [Zero α]
-- given
  (h_k : s.length > k)
  (h_d : k > d)
  (X : NDArray α s)
  (i : Fin s[d])
  (n : ℕ) :
-- imply
  (X.resize ⟨k, h_k⟩ n).select ⟨d, by grind⟩ ⟨i, by grind⟩ ≃ (X.select ⟨d, by grind⟩ i).resize ⟨k - 1, by grind⟩ n := by
-- proof
  have h_i := i.isLt
  have h_d_length : d < s.length := by omega
  have h_set_d : (s.set k n)[d]'(by simp; omega) = s[d] :=
    GetSet.eq.Get.of.Gt.GtLength h_d_length h_d n
  have h_n : (s.set k n).eraseIdx d = (s.eraseIdx d).set (k - 1) n := by
    rw [EraseIdxSet.eq.SetEraseIdx.of.Gt h_d]
  apply SEq.of.SEqDataS.Eq.ndarray
  · exact h_n
  ·
    have h_len1 : ((⟨i, ((s.set k n).take (d + 1)).prod, ((s.set k n)[d]'(by simp; omega))⟩ : Slice).length ((s.set k n).take (d + 1)).prod * ((s.set k n).drop (d + 1)).prod) = ((s.set k n).eraseIdx d).prod :=
      MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := s.set k n) (d := d) (i := i) (by grind) (by simp [h_set_d])
    have h_prod1 : (s.set k n).prod = (s.take k).prod * (n * (s.drop (k + 1)).prod) :=
      ProdSet.eq.MulProd_Mul_Prod.of.GtLength (s := s) (i := k) h_k n
    have h_prod0 : ((s.eraseIdx d).set (k - 1) n).prod = ((s.eraseIdx d).take (k - 1)).prod * (n * ((s.eraseIdx d).drop (k - 1 + 1)).prod) :=
      ProdSet.eq.MulProd_Mul_Prod.of.GtLength (s := s.eraseIdx d) (i := k - 1) (by grind) n
    have h_len0 : ((⟨i, (s.take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod) = (s.eraseIdx d).prod :=
      MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := s) (d := d) (i := i) h_d_length h_i
    apply SEq.of.All_EqGetS.Eq.fun (h_n := congrArg List.prod h_n)
    intro t
    have hcast : ∀ {m p : ℕ} (h : m = p) (v : Fin m → α),
        cast (congrArg (fun n => Fin n → α) h) v = v ∘ Fin.cast h.symm := by
      intro m p h v
      funext j
      simpa only [Function.comp_apply] using GetCast.eq.Get.of.Eq.fun h v j
    simp only [NDArray.select, NDArray.resize, GetElem.fin]
    rw [GetCast.eq.Get.of.Eq.fun (h := h_len1)]
    rw [GetCast.eq.Get.of.Eq.fun (h := h_prod0.symm)]
    rw [hcast h_prod1.symm]
    rw [hcast h_len0]
    set F1 : Fin ((s.take k).prod * (n * (s.drop (k + 1)).prod)) → α :=
      Function.flatten fun j => Function.resize (Function.splitAt X.data k j) (n * (s.drop (k + 1)).prod)
    set F0 : Fin ((⟨i, (s.take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod) → α :=
      Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1)) ⟨i, (s.take (d + 1)).prod, s[d]⟩)
    have h_d_lt1 : d < (s.set k n).length := by simp; omega
    let sl1 : Slice := ⟨i, ((s.set k n).take (d + 1)).prod, (s.set k n).get ⟨d, h_d_lt1⟩⟩
    let sl0 : Slice := ⟨i, (s.take (d + 1)).prod, s[d]⟩
    let u := Fin.cast h_len1.symm t
    let v := Fin.cast h_prod0 (Fin.cast (congrArg List.prod h_n) t)
    change Function.flatten (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1) u =
      Function.flatten (fun i_1 => Function.resize (Function.splitAt (F0 ∘ Fin.cast h_len0.symm) (k - 1) i_1) (n * ((s.eraseIdx d).drop (k - 1 + 1)).prod)) v
    let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul u.isLt
    have h_q := q.isLt
    have h_r := r.isLt
    let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
    let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul v.isLt
    let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
    have hu_val : (↑u : ℕ) = ↑t := rfl
    have hv_val : (↑v : ℕ) = ↑t := rfl
    rw [hu_val] at h_qr h_q_div h_r_mod
    rw [hv_val] at h_q'r' h_q'_div h_r'_mod
    have h_flat_l : Function.flatten (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1) u =
        (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1) q r := by
      change (Function.flatten (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1))[u] = _
      exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q) (j := r) (h_t := h_qr) _
    have h_flat_r : Function.flatten (fun i_1 => Function.resize (Function.splitAt (F0 ∘ Fin.cast h_len0.symm) (k - 1) i_1) (n * ((s.eraseIdx d).drop (k - 1 + 1)).prod)) v =
        Function.resize (Function.splitAt (F0 ∘ Fin.cast h_len0.symm) (k - 1) q') (n * ((s.eraseIdx d).drop (k - 1 + 1)).prod) r' := by
      change (Function.flatten (fun i_1 => Function.resize (Function.splitAt (F0 ∘ Fin.cast h_len0.symm) (k - 1) i_1) (n * ((s.eraseIdx d).drop (k - 1 + 1)).prod)))[v] = _
      exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q') (j := r') (h_t := h_q'r') _
    rw [h_flat_l, h_flat_r]
    have h_i1 : i.val < (s.set k n)[d] := by
      rwa [h_set_d]
    have h_bound : ↑q * (s.set k n)[d] + ↑i < ((s.set k n).take (d + 1)).prod := by
      exact LtAddMul.of.Lt.Lt_Div.Dvd (Get.dvd.ProdTake.of.GtLength h_d_lt1) (by rwa [List.DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_d_lt1 (by grind), ← LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_d_lt1 h_i1]) h_i1
    have h_slice : (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1) q =
        Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1) ⟨↑q * (s.set k n)[d] + ↑i, h_bound⟩ := by
      have h := GetGetSlice.eq.Get.of.GtGet.GtLength.fun (s := s.set k n) (d := d) (j := i.val) h_d_lt1 h_i1 (v := Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) (i := q)
      simp only [GetElem.getElem, sl1] at h ⊢
      exact h
    dsimp only [sl1] at h_slice
    rw [h_slice]
    have h_bound2 : (⟨↑q * (s.set k n)[d] + ↑i, h_bound⟩ : Fin ((s.set k n).take (d + 1)).prod) * ((s.set k n).drop (d + 1)).prod + ↑r < (s.set k n).prod := by
      rw [Prod.eq.MulProdS (s.set k n) (d + 1)]
      apply AddMul.lt.Mul
    have h_split_l : Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1) ⟨↑q * (s.set k n)[d] + ↑i, h_bound⟩ r =
        (F1 ∘ Fin.cast h_prod1) ⟨↑(⟨↑q * (s.set k n)[d] + ↑i, h_bound⟩ : Fin ((s.set k n).take (d + 1)).prod) * ((s.set k n).drop (d + 1)).prod + ↑r, h_bound2⟩ := by
      have h := GetSplitAt.eq.Get_AddMul_ProdDrop.fun (s := s.set k n) (d := d + 1) (v := F1 ∘ Fin.cast h_prod1) (i := ⟨↑q * (s.set k n)[d] + ↑i, h_bound⟩) (j := r)
      simp only [GetElem.getElem] at h ⊢
      exact h
    rw [h_split_l]
    simp only [Function.comp_apply]
    have h_lt1 : (↑q * (s.set k n)[d] + ↑i) * ((s.set k n).drop (d + 1)).prod + ↑r < (s.take k).prod * (n * (s.drop (k + 1)).prod) := by
      rw [← h_prod1, Prod.eq.MulProdS (s.set k n) (d + 1)]
      exact AddMul.lt.Mul (⟨↑q * (s.set k n)[d] + ↑i, h_bound⟩ : Fin ((s.set k n).take (d + 1)).prod) r
    let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_lt1
    let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
    have h_flat1 : F1 (Fin.cast h_prod1 ⟨(↑q * (s.set k n)[d] + ↑i) * ((s.set k n).drop (d + 1)).prod + ↑r, h_bound2⟩) =
        Function.resize (Function.splitAt X.data k qₐ) (n * (s.drop (k + 1)).prod) rₐ := by
      change (Function.flatten fun j => Function.resize (Function.splitAt X.data k j) (n * (s.drop (k + 1)).prod))[Fin.cast h_prod1 ⟨(↑q * (s.set k n)[d] + ↑i) * ((s.set k n).drop (d + 1)).prod + ↑r, h_bound2⟩] = _
      exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := qₐ) (j := rₐ) (h_t := h_qₐrₐ) _
    rw [h_flat1]
    have h_resize_l := GetResize.eq.Ite_Get_Mod.fun (v := Function.splitAt X.data k qₐ) (i := rₐ)
    simp only [GetElem.getElem] at h_resize_l
    rw [h_resize_l]
    have h_resize_r := GetResize.eq.Ite_Get_Mod.fun (v := Function.splitAt (F0 ∘ Fin.cast h_len0.symm) (k - 1) q') (i := r')
    simp only [GetElem.getElem] at h_resize_r
    rw [h_resize_r]
    simp only [h_set_d] at *
    simp only [DropEraseIdx.eq.Drop.of.Le (show d ≤ k by omega), show k - 1 + 1 = k by omega] at h_rₐ_mod h_r'_mod
    rw [MulAdd.eq.AddMulS] at h_qₐrₐ
    simp [ProdDropSet.eq.MulProdDropTake.of.Ge.GtLength h_k (show k ≥ d + 1 by omega) n] at h_qₐrₐ h_qr
    rw [MulMul.eq.Mul_Mul (b := n), Mul_Mul.eq.MulMul] at h_qₐrₐ h_qr
    rw [Mul_Mul.eq.MulMul (a := i.val), AddMulS.eq.MulAdd] at h_qₐrₐ
    have h_mod_r := ModEq.of.AddMul h_qₐrₐ
    have h_mod_t := ModEq.of.Eq_AddMul h_qr
    have h_mod_rₐ := ModEq.of.Eq_Mod h_rₐ_mod
    have h_mod := (h_mod_t.trans h_mod_r).trans h_mod_rₐ
    simp [ModEq] at h_mod
    dsimp only [u, v] at *
    split_ifs with h_l h_r
    ·
      have h_pos_l : 0 < (s.drop k).prod := by
        by_contra h
        have h0 : (s.drop k).prod = 0 := by omega
        rw [h0] at h_l
        simp at h_l
      let jl : Fin (s.drop k).prod := ⟨↑rₐ % (s.drop k).prod, Nat.mod_lt _ h_pos_l⟩
      have h_bound4 : qₐ * (s.drop k).prod + ↑jl < s.prod := by
        rw [Prod.eq.MulProdS s k]
        apply AddMul.lt.Mul
      have h_split_l2 : Function.splitAt X.data k qₐ jl =
          X.data ⟨↑qₐ * (s.drop k).prod + ↑jl, h_bound4⟩ := by
        have h := GetSplitAt.eq.Get_AddMul_ProdDrop.fun (s := s) (d := k) (v := X.data) (i := qₐ) (j := jl)
        simp only [GetElem.getElem] at h ⊢
        exact h
      change Function.splitAt X.data k qₐ jl = _
      rw [h_split_l2]
      have h_pos2 : 0 < ((s.eraseIdx d).drop (k - 1)).prod := by
        by_contra h
        have h0 : ((s.eraseIdx d).drop (k - 1)).prod = 0 := by omega
        rw [h0] at h_r
        simp at h_r
      let jr : Fin ((s.eraseIdx d).drop (k - 1)).prod := ⟨↑r' % ((s.eraseIdx d).drop (k - 1)).prod, Nat.mod_lt _ h_pos2⟩
      have h_bound3 : ↑q' * ((s.eraseIdx d).drop (k - 1)).prod + ↑jr < (s.eraseIdx d).prod := by
        rw [Prod.eq.MulProdS (s.eraseIdx d) (k - 1)]
        apply AddMul.lt.Mul
      have h_split_r : Function.splitAt (F0 ∘ Fin.cast h_len0.symm) (k - 1) q' jr =
          (F0 ∘ Fin.cast h_len0.symm) ⟨↑q' * ((s.eraseIdx d).drop (k - 1)).prod + ↑jr, h_bound3⟩ := by
        have h := GetSplitAt.eq.Get_AddMul_ProdDrop.fun (s := s.eraseIdx d) (d := k - 1) (v := F0 ∘ Fin.cast h_len0.symm) (i := q') (j := jr)
        simp only [GetElem.getElem] at h ⊢
        exact h
      change _ = Function.splitAt (F0 ∘ Fin.cast h_len0.symm) (k - 1) q' jr
      rw [h_split_r]
      simp only [Function.comp_apply]
      have h_lt2 : ↑q' * ((s.eraseIdx d).drop (k - 1)).prod + ↑jr < (⟨i, (s.take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod := by
        simp only [GetElem.getElem] at h_len0 ⊢
        rw [h_len0, Prod.eq.MulProdS (s.eraseIdx d) (k - 1)]
        exact AddMul.lt.Mul.of.Lt q'.isLt jr
      let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_lt2
      have h_qₑ := qₑ.isLt
      let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
      have h_flat2 : F0 (Fin.cast h_len0.symm ⟨↑q' * ((s.eraseIdx d).drop (k - 1)).prod + ↑jr, h_bound3⟩) =
          (Function.getSliceFin (Function.splitAt X.data (d + 1)) sl0) qₑ rₑ := by
        change (Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1)) sl0))[Fin.cast h_len0.symm ⟨↑q' * ((s.eraseIdx d).drop (k - 1)).prod + ↑jr, h_bound3⟩] = _
        exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := qₑ) (j := rₑ) (h_t := h_qₑrₑ) _
      rw [h_flat2]
      have h_bound5 : ↑qₑ * s[d] + ↑i < (s.take (d + 1)).prod := by
        exact LtAddMul.of.Lt.Lt_Div.Dvd (Get.dvd.ProdTake.of.GtLength h_d_length) (by rwa [List.DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_d_length (by grind), ← LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp (s := s) (d := d) (i := i.val) h_d_length h_i]) h_i
      have h_slice_r : (Function.getSliceFin (Function.splitAt X.data (d + 1)) sl0) qₑ =
          Function.splitAt X.data (d + 1) ⟨↑qₑ * s[d] + ↑i, h_bound5⟩ := by
        have h := GetGetSlice.eq.Get.of.GtGet.GtLength.fun (s := s) (d := d) (j := i.val) h_d_length h_i (v := Function.splitAt X.data (d + 1)) (i := qₑ)
        simp only [GetElem.getElem, sl0] at h ⊢
        exact h
      dsimp only [sl0] at h_slice_r
      rw [h_slice_r]
      have h_bound6 : (⟨↑qₑ * s[d] + ↑i, h_bound5⟩ : Fin (s.take (d + 1)).prod) * (s.drop (d + 1)).prod + ↑rₑ < s.prod := by
        rw [Prod.eq.MulProdS s (d + 1)]
        apply AddMul.lt.Mul
      have h_split_r2 : Function.splitAt X.data (d + 1) ⟨↑qₑ * s[d] + ↑i, h_bound5⟩ rₑ =
          X.data ⟨↑(⟨↑qₑ * s[d] + ↑i, h_bound5⟩ : Fin (s.take (d + 1)).prod) * (s.drop (d + 1)).prod + ↑rₑ, h_bound6⟩ := by
        have h := GetSplitAt.eq.Get_AddMul_ProdDrop.fun (s := s) (d := d + 1) (v := X.data) (i := ⟨↑qₑ * s[d] + ↑i, h_bound5⟩) (j := rₑ)
        simp only [GetElem.getElem] at h ⊢
        exact h
      rw [h_split_r2]
      apply congrArg
      apply Fin.ext
      simp only [jl]
      simp [EqAddSub.of.Ge (show k ≥ 1 by omega)] at h_r'_mod h_q'_div h_qₑ_div h_rₑ_mod
      simp [DropEraseIdx.eq.Drop.of.Le (show d ≤ k - 1 by omega)] at h_qₑ_div h_rₑ_mod h_q'_div
      simp [ProdDrop.eq.MulProdSDrop.of.Le (show d + 1 ≤ k by omega) s] at *
      simp [Div_Mul.eq.DivDiv.comm] at h_qₑ_div
      conv_rhs => rw [MulProdSDrop.eq.ProdDrop.of.Le (show d + 1 ≤ k by omega)]
      rw [MulAdd.eq.AddMulS]
      simp [EqAddSub.of.Ge (show k ≥ 1 by omega)] at h_qₑ_div h_rₑ_mod
      rw [DropEraseIdx.eq.Drop.of.Le (show d ≤ k by omega)] at h_q'_div
      rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₑ_div
      dsimp only [jr] at h_qₑ_div h_rₑ_mod h_qₑrₑ
      simp only [DropEraseIdx.eq.Drop.of.Le (show d ≤ k - 1 by omega), show k - 1 + 1 = k by omega] at h_qₑ_div h_rₑ_mod h_qₑrₑ
      simp only [DivMod.eq.Zero] at h_qₑ_div
      simp at h_qₑ_div
      rw [Mod_Mul.eq.AddMul_Mod.of.Ne_0 (by grind)] at h_rₑ_mod
      rw [MulMul.eq.Mul_Mul]
      rw [Mul_ProdDrop_Add_1.eq.ProdDrop.of.GtLength (by grind)]
      simp [ProdDropSet.eq.MulProdDropTake.of.Ge.GtLength h_k (show k ≥ d + 1 by omega) n] at h_qₐ_div h_rₐ_mod h_q_div h_r_mod
      simp [h_qₐ_div, h_rₐ_mod]
      rw [AddAdd.comm]
      rw [MulMul.eq.Mul_Mul (b := n)]
      rw [Mul_Mul.eq.MulMul]
      simp
      rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
      rw [MulAdd.eq.AddMulS]
      rw [MulMul.eq.Mul_Mul]
      rw [MulProdSDrop.eq.ProdDrop.of.Le (by omega)]
      rw [MulAdd.eq.AddMulS]
      conv_lhs =>
        arg 1
        rw [AddAdd.comm]
      rw [AddAdd.comm]
      congr 1
      simp [h_q_div, h_r_mod, h_q'_div, h_r'_mod, h_qₑ_div, h_rₑ_mod]
      rw [MulMul.rotate (b := n)]
      rw [ModMod_Mul.eq.Mod.left]
      rw [DivMod_Mul.eq.ModDiv]
      rw [MulMul.eq.Mul_Mul]
      rw [Mul_ProdDrop_Add_1.eq.ProdDrop.of.GtLength h_d_length]
      rw [DivDiv.eq.Div_Mul]
      ring_nf
    ·
      simp only [DropEraseIdx.eq.Drop.of.Le (show d ≤ k - 1 by omega), DropEraseIdx.eq.Drop.of.Le (show d ≤ k by omega), show k - 1 + 1 = k by omega] at h_l h_r
      omega
    ·
      rename_i h_r
      simp only [DropEraseIdx.eq.Drop.of.Le (show d ≤ k - 1 by omega), DropEraseIdx.eq.Drop.of.Le (show d ≤ k by omega), show k - 1 + 1 = k by omega] at h_l h_r
      omega
    ·
      rfl


-- created on 2026-07-30
-- updated on 2026-12-20
