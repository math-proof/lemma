import Lemma.List.AddMul_ProdDrop_Add_1.lt.ProdDrop.Lt_ProdDrop_Add_1.Lt_Get.Lt_Length
import Lemma.List.AddMul_ProdDrop.lt.Prod.Lt_ProdDrop.Lt_ProdTake
import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.ProdTake_Add_1.eq.MulProdSetTake.Ne.GtLength
import Lemma.List.EraseIdxSet.eq.SetEraseIdx.Lt
import Lemma.List.GetSet.eq.Get.Lt.GtLength
import Lemma.List.ProdDrop_Add_1.dvd.ProdDropEraseIdx.Ge
import Lemma.List.ModAddMul_ProdDrop_Add_1Mod_ProdDropSet.lt.MulDivMul_ProdDrop_Add_1_ProdDrop.is.Mod_Mul_MulProdSDrop_Add_1.lt.MulDivMul_ProdDrop_Add_1_ProdDropEraseIdx.Lt_MulProd_Mul_ProdDropEraseIdx.Lt
import Lemma.Nat.ModAdd.eq.Mod.of.Dvd
import Lemma.Nat.DivMod_Mul.eq.ModDiv
import Lemma.Tensor.DataResize.as.FlattenMapSplitAtData
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetGetSlice.eq.Get.of.GtGet.GtLength
import Lemma.Vector.GetResize.eq.Ite_Get_Mod
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Def.Tensor.Tensor_Set.Nat.FinLength
open Nat List Bool Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.SelectResize.as.ResizeSelect.of.Lt)
- [comm](?lemma=Tensor.ResizeSelect.as.SelectResize.of.Lt)
- [cast](?lemma=Tensor.SelectResize.eq.Cast_ResizeSelect.of.Lt)
-/
@[path, comm, cast]
private lemma main
  [Zero α]
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_k : k < d)
  (X : Tensor α s)
  (i : Fin s[d])
  (n : ℕ) :
-- imply
  (X.resize ⟨k, h_k.trans d.isLt⟩ n).select ⟨d, by grind⟩ ⟨i, by grind⟩ ≃ (X.select d i).resize ⟨k, by grind⟩ n := by
-- proof
  apply SEq.of.SEqDataS.Eq
  ·
    simp
    grind
  ·
    rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
    conv_rhs => rw [DataResize.eq.Cast_FlattenMapSplitAtData]
    have h_length_slice := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (s := s.set k n) (d := d) (i := i) (by grind) (by grind)
    rw [ProdTakeMapCast.eq.ProdTake] at h_length_slice
    simp at h_length_slice
    have h_prod_set := ProdSet.eq.MulProd_Mul_Prod.of.GtLength (s := s.eraseIdx d) (i := k) (by grind) n
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp [← h_length_slice]
    ·
      simp [h_prod_set]
    ·
      simp
      apply SEq.of.All_EqGetS.Eq.fin
      ·
        intro t
        have h_t := t.isLt
        let ⟨q, r, h_qr⟩ := Fin.Any_Eq_AddMul.Lt_Mul h_t
        let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
        have h_q := q.isLt
        have h_r := r.isLt
        have h_s := LengthSet.eq.Length s k n
        have h_d_lt_length := d.isLt
        simp only [← h_s] at h_d_lt_length
        have h_length_slice' := LengthSlice.eq.ProdTake.of.GtGet.GtLength (i := i) h_d_lt_length (show ↑i < (s.set k n)[d] by grind)
        rw [ProdTakeMapCast.eq.ProdTake] at h_length_slice'
        simp only [h_length_slice'] at h_q
        simp [h_length_slice] at h_t
        rw [EraseIdxSet.eq.SetEraseIdx.Lt h_k] at h_t
        rw [h_prod_set] at h_t
        let ⟨q', r', h_q'r'⟩ := Fin.Any_Eq_AddMul.Lt_Mul h_t
        let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
        repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
        simp
        rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
        rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
        simp [GetSet.eq.Get.Lt.GtLength d.isLt h_k]
        rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
        simp [DataResize.eq.Cast_FlattenMapSplitAtData]
        have h_length_slice := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (s := s) (d := d) (i := i) (by grind) (by grind)
        rw [ProdTakeMapCast.eq.ProdTake] at h_length_slice
        rw [GetCast.eq.Get.of.Eq.fin (by simp [ProdSet.eq.MulProd_Mul_Prod.of.GtLength (Lt.of.Lt.Lt h_k d.isLt)])]
        have h_lt : (↑q * s[d] + ↑i) * ((s.set k n).drop (↑d + 1)).prod + ↑r < (s.take k).prod * (n * (s.drop (k + 1)).prod) := by
          rw [MulProd_Mul_Prod.eq.ProdSet.of.GtLength (by grind) n]
          apply AddMul_ProdDrop.lt.Prod.Lt_ProdDrop.Lt_ProdTake _ h_r
          apply Nat.lt_of_lt_of_eq _ (MulProdSetTake.eq.ProdTake_Add_1.Ne.GtLength d.isLt (Ne.of.Lt h_k) n)
          apply AddMul.lt.Mul.of.Lt.Lt _ i.isLt
          rwa [TakeSet.eq.SetTake.of.Lt h_k] at h_q
        let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Fin.Any_Eq_AddMul.Lt_Mul h_lt
        let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
        simp
        erw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
        simp [GetResize.eq.Ite_Get_Mod.fin]
        simp only [DropSet.eq.Drop.Lt (show k < d + 1 by omega)] at h_rₐ_mod h_r'_mod
        simp only [ProdDropEraseIdx.eq.MulProdSDrop.Ge (show d ≥ k + 1 by grind)] at h_r'_mod
        split_ifs with h_rₐ? h_r' h_r'
        ·
          simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          rw [GetCast.eq.Get.of.Eq.fin (by grind)]
          simp
          have h_lt : ↑q' * ((s.eraseIdx d).drop k).prod + ↑r' % ((s.eraseIdx d).drop k).prod < (⟨↑i, ↑(s.take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod := by
            have h_length_slice' : (⟨↑i, ↑(s.take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod = (s.eraseIdx d).prod := h_length_slice
            rw [h_length_slice']
            rw [Prod.eq.MulProdS (s.eraseIdx d) k]
            apply AddMul.lt.Mul.of.Lt.Lt q'.isLt
            apply LtMod.of.Gt_0
            grind
          let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Fin.Any_Eq_AddMul.Lt_Mul h_lt
          let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
          erw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₕrₕ]
          erw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
          erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          apply congrArg
          simp
          have h_k' := Le.of.Lt h_k
          rw [ModAdd.eq.Mod.of.Dvd.left (Dvd_Mul.Dvd (ProdDrop_Add_1.dvd.ProdDropEraseIdx.Ge h_k' s) q')] at h_rₕ_mod
          simp [ProdDropEraseIdx.eq.MulProdSDrop.Ge h_k'] at h_qₕ_div h_rₕ_mod h_q'_div h_r'_mod
          simp [ProdDropEraseIdx.eq.MulProdSDrop.Ge (show d ≥ k + 1 by grind)] at h_q'_div h_r'_mod
          rw [Mul_Mul.eq.MulMul] at h_qₕ_div
          rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₕ_div
          simp [h_rₕ_mod]
          simp [DropSet.eq.Drop.Lt (show k < d + 1 by omega)] at h_qₐ_div h_rₐ_mod h_q_div h_r_mod h_r
          simp [ProdDrop.eq.MulProdSDrop.Le (show k + 1 ≤ d by omega) s] at h_qₐ_div h_rₐ_mod
          rw [MulAdd.eq.AddMulS, MulMul.eq.Mul_Mul] at h_qₐ_div h_rₐ_mod ⊢
          rw [Mul_ProdDrop_Add_1.eq.ProdDrop.of.GtLength d.isLt] at h_qₐ_div h_rₐ_mod ⊢
          simp [Mul_Mul.eq.MulMul, Div_Mul.eq.DivDiv.comm] at h_qₐ_div
          rw [AddAdd.comm] at h_qₐ_div
          conv at h_qₐ_div =>
            rhs
            arg 1
            arg 1
            arg 1
            rw [AddAdd.eq.Add_Add]
          have h_lt_ir := AddMul_ProdDrop_Add_1.lt.ProdDrop.Lt_ProdDrop_Add_1.Lt_Get.Lt_Length d.isLt i.isLt h_r
          conv at h_qₐ_div =>
            rhs
            arg 1
            arg 1
            rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
          rw [Div.eq.Zero.of.Lt (n := (s.drop d).prod) (by grind)] at h_qₐ_div
          simp [DivDiv.eq.Div_Mul.comm] at h_qₐ_div
          rw [Mul_Mul.eq.MulMul] at h_rₐ_mod
          rw [AddAdd.eq.Add_Add] at h_rₐ_mod
          rw [Mod_Mul.eq.AddMul_Mod.of.Lt h_lt_ir] at h_rₐ_mod
          simp [h_qₐ_div, h_rₐ_mod]
          conv_rhs => rw [AddAdd.comm]
          rw [ProdDrop.eq.MulProdSDrop.Le (i := k) (j := d) (by omega)]
          rw [ProdDrop.eq.Mul_ProdDrop_Add_1.of.GtLength (show (s.take ↑d).length > k by grind)]
          rw [GetTake.eq.Get.Lt_LengthTake (by grind)]
          rw [Mod_Mul.eq.AddMul_Mod.of.Lt h_lt_ir]
          rw [Add_Add.eq.AddAdd]
          rw [Add_Add.eq.AddAdd]
          rw [AddAdd.eq.Add_Add]
          rw [Add_Add.eq.AddAdd]
          rw [AddAdd.comm]
          congr 1
          simp [h_q_div, h_r_mod, h_q'_div, h_r'_mod, h_qₕ_div]
          rw [MulAdd.eq.AddMulS]
          simp [Mul_Mul.eq.MulMul, Div_Mul.eq.DivDiv.comm]
          rw [ProdDrop.eq.Mul_ProdDrop_Add_1.of.GtLength (s := s.take ↑d) (i := k) (by grind)]
          rw [GetTake.eq.Get.Lt_LengthTake (by grind)]
          congr 1
          ·
            ring_nf
          ·
            conv_rhs => rw [MulMul.eq.Mul_Mul.permute (a := s[k])]
            rw [DivMod_Mul.eq.ModDiv]
            rw [MulMul.eq.Mul_Mul.permute]
            rw [DivMod_Mul.eq.ModDiv]
        ·
          rw [h_r'_mod] at h_r'
          rw [← List.ModAddMul_ProdDrop_Add_1Mod_ProdDropSet.lt.MulDivMul_ProdDrop_Add_1_ProdDrop.is.Mod_Mul_MulProdSDrop_Add_1.lt.MulDivMul_ProdDrop_Add_1_ProdDropEraseIdx.Lt_MulProd_Mul_ProdDropEraseIdx.Lt h_k h_t (i := i)] at h_r'
          grind
        ·
          rw [h_r'_mod] at h_r'
          rw [← List.ModAddMul_ProdDrop_Add_1Mod_ProdDropSet.lt.MulDivMul_ProdDrop_Add_1_ProdDrop.is.Mod_Mul_MulProdSDrop_Add_1.lt.MulDivMul_ProdDrop_Add_1_ProdDropEraseIdx.Lt_MulProd_Mul_ProdDropEraseIdx.Lt h_k h_t (i := i)] at h_r'
          grind
        ·
          rfl
      ·
        simp [h_length_slice]
        rw [EraseIdxSet.eq.SetEraseIdx.Lt h_k]
        rw [h_prod_set]

@[path, comm, cast]
private lemma ndarray
  [Zero α]
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_k : k < d)
  (X : NDArray α s)
  (i : Fin s[d])
  (n : ℕ) :
-- imply
  (X.resize ⟨k, h_k.trans d.isLt⟩ n).select ⟨d, by grind⟩ ⟨i, by grind⟩ ≃ (X.select d i).resize ⟨k, by grind⟩ n := by
-- proof
  have h_i := i.isLt
  have h_d_length : d < s.length := by omega
  have h_set_d : (s.set k n)[d.val]'(by simp) = s[d.val]'(by simp) := by
    simpa using GetSet.eq.Get.Lt.GtLength d.isLt h_k n
  have h_n : (s.set k n).eraseIdx d = (s.eraseIdx d).set k n := by
    rw [EraseIdxSet.eq.SetEraseIdx.Lt h_k]
  apply SEq.of.SEqDataS.Eq.ndarray
  · exact h_n
  ·
    have h_len1 : ((⟨i, ((s.set k n).take (d + 1)).prod, ((s.set k n)[d.val]'(by simp) : ℕ)⟩ : Slice).length ((s.set k n).take (d + 1)).prod * ((s.set k n).drop (d + 1)).prod) = ((s.set k n).eraseIdx d).prod :=
      MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := s.set k n) (d := d) (i := i) (by grind) (by rwa [h_set_d])
    have h_prod1 : (s.set k n).prod = (s.take k).prod * (n * (s.drop (k + 1)).prod) :=
      ProdSet.eq.MulProd_Mul_Prod.of.GtLength (s := s) (i := k) (by grind) n
    have h_prod0 : ((s.eraseIdx d).set k n).prod = ((s.eraseIdx d).take k).prod * (n * ((s.eraseIdx d).drop (k + 1)).prod) :=
      ProdSet.eq.MulProd_Mul_Prod.of.GtLength (s := s.eraseIdx d) (i := k) (by grind) n
    have h_len0 : ((⟨i, (s.take (d + 1)).prod, s[d.val]'(by simp)⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod) = (s.eraseIdx d).prod :=
      MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := s) (d := d) (i := i) h_d_length h_i
    apply SEq.of.All_EqGetS.Eq.fun (h_n := congrArg List.prod h_n)
    intro t
    have h_t : (↑t : ℕ) < ((s.eraseIdx d).take k).prod * (n * ((s.eraseIdx d).drop (k + 1)).prod) := by
      simpa only [← h_prod0, ← congrArg List.prod h_n] using t.isLt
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
    set F0 : Fin ((⟨i, (s.take (d + 1)).prod, s[d.val]'(by simp)⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod) → α :=
      Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1)) ⟨i, (s.take (d + 1)).prod, s[d.val]'(by simp)⟩)
    have h_d_lt1 : d < (s.set k n).length := by simp
    let sl1 : Slice := ⟨i, ((s.set k n).take (d + 1)).prod, (s.set k n).get ⟨d, h_d_lt1⟩⟩
    let sl0 : Slice := ⟨i, (s.take (d + 1)).prod, s[d.val]'(by simp)⟩
    let u := Fin.cast h_len1.symm t
    let v := Fin.cast h_prod0 (Fin.cast (congrArg List.prod h_n) t)
    change Function.flatten (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1) u =
      Function.flatten (fun i_1 => Function.resize (Function.splitAt (F0 ∘ Fin.cast h_len0.symm) k i_1) (n * ((s.eraseIdx d).drop (k + 1)).prod)) v
    let ⟨q, r, h_qr⟩ := Fin.Any_Eq_AddMul.Lt_Mul u.isLt
    have h_q := q.isLt
    have h_r := r.isLt
    let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
    let ⟨q', r', h_q'r'⟩ := Fin.Any_Eq_AddMul.Lt_Mul v.isLt
    let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
    have hu_val : (↑u : ℕ) = ↑t := rfl
    have hv_val : (↑v : ℕ) = ↑t := rfl
    rw [hu_val] at h_qr h_q_div h_r_mod
    rw [hv_val] at h_q'r' h_q'_div h_r'_mod
    have h_flat_l : Function.flatten (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1) u =
        (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1) q r := by
      change (Function.flatten (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1))[u] = _
      exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q) (j := r) (h_t := h_qr) _
    have h_flat_r : Function.flatten (fun i_1 => Function.resize (Function.splitAt (F0 ∘ Fin.cast h_len0.symm) k i_1) (n * ((s.eraseIdx d).drop (k + 1)).prod)) v =
        Function.resize (Function.splitAt (F0 ∘ Fin.cast h_len0.symm) k q') (n * ((s.eraseIdx d).drop (k + 1)).prod) r' := by
      change (Function.flatten (fun i_1 => Function.resize (Function.splitAt (F0 ∘ Fin.cast h_len0.symm) k i_1) (n * ((s.eraseIdx d).drop (k + 1)).prod)))[v] = _
      exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q') (j := r') (h_t := h_q'r') _
    rw [h_flat_l, h_flat_r]
    have h_i1 : i.val < (s.set k n)[d.val]'(by simp) := by
      rwa [h_set_d]
    have h_bound : ↑q * (s.set k n)[d.val]'(by simp) + ↑i < ((s.set k n).take (d + 1)).prod := by
      exact LtAddMul.of.Lt.Lt_Div.Dvd (Get.dvd.ProdTake.of.GtLength h_d_lt1) (by rwa [List.DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_d_lt1 (by grind), ← LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_d_lt1 h_i1]) h_i1
    have h_slice : (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1) q =
        Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1) ⟨↑q * (s.set k n)[d.val]'(by simp) + ↑i, h_bound⟩ := by
      have h := GetGetSlice.eq.Get.of.GtGet.GtLength.fun (s := s.set k n) (d := d) (j := i.val) h_d_lt1 h_i1 (v := Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) (i := q)
      simp only [GetElem.getElem, sl1] at h ⊢
      exact h
    dsimp only [sl1] at h_slice
    rw [h_slice]
    have h_bound2 : (⟨↑q * (s.set k n)[d.val]'(by simp) + ↑i, h_bound⟩ : Fin ((s.set k n).take (d + 1)).prod) * ((s.set k n).drop (d + 1)).prod + ↑r < (s.set k n).prod := by
      rw [Prod.eq.MulProdS (s.set k n) (d + 1)]
      apply AddMul.lt.Mul
    have h_split_l : Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1) ⟨↑q * (s.set k n)[d.val]'(by simp) + ↑i, h_bound⟩ r =
        (F1 ∘ Fin.cast h_prod1) ⟨↑(⟨↑q * (s.set k n)[d.val]'(by simp) + ↑i, h_bound⟩ : Fin ((s.set k n).take (d + 1)).prod) * ((s.set k n).drop (d + 1)).prod + ↑r, h_bound2⟩ := by
      have h := GetSplitAt.eq.Get_AddMul_ProdDrop.fun (s := s.set k n) (d := d + 1) (v := F1 ∘ Fin.cast h_prod1) (i := ⟨↑q * (s.set k n)[d.val]'(by simp) + ↑i, h_bound⟩) (j := r)
      simp only [GetElem.getElem] at h ⊢
      exact h
    rw [h_split_l]
    simp only [Function.comp_apply]
    have h_lt1 : (↑q * (s.set k n)[d.val]'(by simp) + ↑i) * ((s.set k n).drop (d + 1)).prod + ↑r < (s.take k).prod * (n * (s.drop (k + 1)).prod) := by
      rw [← h_prod1, Prod.eq.MulProdS (s.set k n) (d + 1)]
      exact AddMul.lt.Mul (⟨↑q * (s.set k n)[d.val]'(by simp) + ↑i, h_bound⟩ : Fin ((s.set k n).take (d + 1)).prod) r
    let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Fin.Any_Eq_AddMul.Lt_Mul h_lt1
    let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
    have h_flat1 : F1 (Fin.cast h_prod1 ⟨(↑q * (s.set k n)[d.val]'(by simp) + ↑i) * ((s.set k n).drop (d + 1)).prod + ↑r, h_bound2⟩) =
        Function.resize (Function.splitAt X.data k qₐ) (n * (s.drop (k + 1)).prod) rₐ := by
      change (Function.flatten fun j => Function.resize (Function.splitAt X.data k j) (n * (s.drop (k + 1)).prod))[Fin.cast h_prod1 ⟨(↑q * (s.set k n)[d.val]'(by simp) + ↑i) * ((s.set k n).drop (d + 1)).prod + ↑r, h_bound2⟩] = _
      exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := qₐ) (j := rₐ) (h_t := h_qₐrₐ) _
    rw [h_flat1]
    have h_resize_l := GetResize.eq.Ite_Get_Mod.fun (v := Function.splitAt X.data k qₐ) (i := rₐ)
    simp only [GetElem.getElem] at h_resize_l
    rw [h_resize_l]
    have h_resize_r := GetResize.eq.Ite_Get_Mod.fun (v := Function.splitAt (F0 ∘ Fin.cast h_len0.symm) k q') (i := r')
    simp only [GetElem.getElem] at h_resize_r
    rw [h_resize_r]
    simp only [h_set_d] at *
    simp only [DropSet.eq.Drop.Lt (show k < d + 1 by omega)] at h_q_div h_r_mod h_rₐ_mod h_r'_mod
    simp only [ProdDropEraseIdx.eq.MulProdSDrop.Ge (show d ≥ k + 1 by grind)] at h_r'_mod
    have h_rₐ_mod_sub := h_rₐ_mod
    rw [h_q_div, h_r_mod] at h_rₐ_mod_sub
    have h_mod_iff := List.ModAddMul_ProdDrop_Add_1Mod_ProdDropSet.lt.MulDivMul_ProdDrop_Add_1_ProdDrop.is.Mod_Mul_MulProdSDrop_Add_1.lt.MulDivMul_ProdDrop_Add_1_ProdDropEraseIdx.Lt_MulProd_Mul_ProdDropEraseIdx.Lt h_k h_t (i := i)
    simp only [DropSet.eq.Drop.Lt (show k < d + 1 by omega)] at h_mod_iff
    have h_iff : (↑rₐ < n * (s.drop (k + 1)).prod / (s.drop k).prod * (s.drop k).prod) ↔
        (↑r' < n * ((s.eraseIdx d).drop (k + 1)).prod / ((s.eraseIdx d).drop k).prod * ((s.eraseIdx d).drop k).prod) := by
      rwa [h_rₐ_mod_sub, h_r'_mod]
    split_ifs with h_l h_rcond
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
      have h_pos2 : 0 < ((s.eraseIdx d).drop k).prod := by
        by_contra h
        have h0 : ((s.eraseIdx d).drop k).prod = 0 := by omega
        rw [h0] at h_rcond
        simp at h_rcond
      let jr : Fin ((s.eraseIdx d).drop k).prod := ⟨↑r' % ((s.eraseIdx d).drop k).prod, Nat.mod_lt _ h_pos2⟩
      have h_bound3 : ↑q' * ((s.eraseIdx d).drop k).prod + ↑jr < (s.eraseIdx d).prod := by
        rw [Prod.eq.MulProdS (s.eraseIdx d) k]
        apply AddMul.lt.Mul
      have h_split_r : Function.splitAt (F0 ∘ Fin.cast h_len0.symm) k q' jr =
          (F0 ∘ Fin.cast h_len0.symm) ⟨↑q' * ((s.eraseIdx d).drop k).prod + ↑jr, h_bound3⟩ := by
        have h := GetSplitAt.eq.Get_AddMul_ProdDrop.fun (s := s.eraseIdx d) (d := k) (v := F0 ∘ Fin.cast h_len0.symm) (i := q') (j := jr)
        simp only [GetElem.getElem] at h ⊢
        exact h
      change _ = Function.splitAt (F0 ∘ Fin.cast h_len0.symm) k q' jr
      rw [h_split_r]
      simp only [Function.comp_apply]
      have h_lt2 : ↑q' * ((s.eraseIdx d).drop k).prod + ↑jr < (⟨i, (s.take (d + 1)).prod, s[d.val]'(by simp)⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod := by
        simp only [GetElem.getElem] at h_len0 ⊢
        rw [h_len0, Prod.eq.MulProdS (s.eraseIdx d) k]
        exact AddMul.lt.Mul.of.Lt q'.isLt jr
      let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Fin.Any_Eq_AddMul.Lt_Mul h_lt2
      have h_qₑ := qₑ.isLt
      let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
      have h_flat2 : F0 (Fin.cast h_len0.symm ⟨↑q' * ((s.eraseIdx d).drop k).prod + ↑jr, h_bound3⟩) =
          (Function.getSliceFin (Function.splitAt X.data (d + 1)) sl0) qₑ rₑ := by
        change (Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1)) sl0))[Fin.cast h_len0.symm ⟨↑q' * ((s.eraseIdx d).drop k).prod + ↑jr, h_bound3⟩] = _
        exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := qₑ) (j := rₑ) (h_t := h_qₑrₑ) _
      rw [h_flat2]
      have h_bound5 : ↑qₑ * s[d.val]'(by simp) + ↑i < (s.take (d + 1)).prod := by
        exact LtAddMul.of.Lt.Lt_Div.Dvd (Get.dvd.ProdTake.of.GtLength h_d_length) (by rwa [List.DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_d_length (by grind), ← LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp (s := s) (d := d) (i := i.val) h_d_length h_i]) h_i
      have h_slice_r : (Function.getSliceFin (Function.splitAt X.data (d + 1)) sl0) qₑ =
          Function.splitAt X.data (d + 1) ⟨↑qₑ * s[d.val]'(by simp) + ↑i, h_bound5⟩ := by
        have h := GetGetSlice.eq.Get.of.GtGet.GtLength.fun (s := s) (d := d) (j := i.val) h_d_length h_i (v := Function.splitAt X.data (d + 1)) (i := qₑ)
        simp only [GetElem.getElem, sl0] at h ⊢
        exact h
      dsimp only [sl0] at h_slice_r
      rw [h_slice_r]
      have h_bound6 : (⟨↑qₑ * s[d.val]'(by simp) + ↑i, h_bound5⟩ : Fin (s.take (d + 1)).prod) * (s.drop (d + 1)).prod + ↑rₑ < s.prod := by
        rw [Prod.eq.MulProdS s (d + 1)]
        apply AddMul.lt.Mul
      have h_split_r2 : Function.splitAt X.data (d + 1) ⟨↑qₑ * s[d.val]'(by simp) + ↑i, h_bound5⟩ rₑ =
          X.data ⟨↑(⟨↑qₑ * s[d.val]'(by simp) + ↑i, h_bound5⟩ : Fin (s.take (d + 1)).prod) * (s.drop (d + 1)).prod + ↑rₑ, h_bound6⟩ := by
        have h := GetSplitAt.eq.Get_AddMul_ProdDrop.fun (s := s) (d := d + 1) (v := X.data) (i := ⟨↑qₑ * s[d.val]'(by simp) + ↑i, h_bound5⟩) (j := rₑ)
        simp only [GetElem.getElem] at h ⊢
        exact h
      rw [h_split_r2]
      apply congrArg
      apply Fin.ext
      simp only [jl]
      dsimp only [jr] at h_qₑ_div h_rₑ_mod h_qₑrₑ
      have h_k' := Le.of.Lt h_k
      rw [ModAdd.eq.Mod.of.Dvd.left (Dvd_Mul.Dvd (ProdDrop_Add_1.dvd.ProdDropEraseIdx.Ge h_k' s) q')] at h_rₑ_mod
      simp [ProdDropEraseIdx.eq.MulProdSDrop.Ge h_k'] at h_qₑ_div h_rₑ_mod h_q'_div h_r'_mod
      simp [ProdDropEraseIdx.eq.MulProdSDrop.Ge (show d ≥ k + 1 by grind)] at h_q'_div h_r'_mod
      rw [Mul_Mul.eq.MulMul] at h_qₑ_div
      rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₑ_div
      simp [h_rₑ_mod]
      simp [DropSet.eq.Drop.Lt (show k < d + 1 by omega)] at h_qₐ_div h_rₐ_mod h_q_div h_r_mod h_r
      simp [ProdDrop.eq.MulProdSDrop.Le (show k + 1 ≤ d by omega) s] at h_qₐ_div h_rₐ_mod
      rw [MulAdd.eq.AddMulS, MulMul.eq.Mul_Mul] at h_qₐ_div h_rₐ_mod ⊢
      rw [Mul_ProdDrop_Add_1.eq.ProdDrop.of.GtLength d.isLt] at h_qₐ_div h_rₐ_mod ⊢
      simp [Mul_Mul.eq.MulMul, Div_Mul.eq.DivDiv.comm] at h_qₐ_div
      rw [AddAdd.comm] at h_qₐ_div
      conv at h_qₐ_div =>
        rhs
        arg 1
        arg 1
        arg 1
        rw [AddAdd.eq.Add_Add]
      have h_lt_ir := AddMul_ProdDrop_Add_1.lt.ProdDrop.Lt_ProdDrop_Add_1.Lt_Get.Lt_Length d.isLt i.isLt h_r
      conv at h_qₐ_div =>
        rhs
        arg 1
        arg 1
        rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
      rw [Div.eq.Zero.of.Lt (n := (s.drop d).prod) (by grind)] at h_qₐ_div
      simp [DivDiv.eq.Div_Mul.comm] at h_qₐ_div
      rw [Mul_Mul.eq.MulMul] at h_rₐ_mod
      rw [AddAdd.eq.Add_Add] at h_rₐ_mod
      rw [Mod_Mul.eq.AddMul_Mod.of.Lt h_lt_ir] at h_rₐ_mod
      simp [h_qₐ_div, h_rₐ_mod]
      conv_rhs => rw [AddAdd.comm]
      rw [ProdDrop.eq.MulProdSDrop.Le (i := k) (j := d) (by omega)]
      rw [ProdDrop.eq.Mul_ProdDrop_Add_1.of.GtLength (show (s.take ↑d).length > k by grind)]
      rw [GetTake.eq.Get.Lt_LengthTake (by grind)]
      rw [Mod_Mul.eq.AddMul_Mod.of.Lt h_lt_ir]
      rw [Add_Add.eq.AddAdd]
      rw [Add_Add.eq.AddAdd]
      rw [AddAdd.eq.Add_Add]
      rw [Add_Add.eq.AddAdd]
      rw [AddAdd.comm]
      congr 1
      simp [h_q_div, h_r_mod, h_q'_div, h_r'_mod, h_qₑ_div]
      rw [MulAdd.eq.AddMulS]
      simp [Mul_Mul.eq.MulMul, Div_Mul.eq.DivDiv.comm]
      rw [ProdDrop.eq.Mul_ProdDrop_Add_1.of.GtLength (s := s.take ↑d) (i := k) (by grind)]
      rw [GetTake.eq.Get.Lt_LengthTake (by grind)]
      congr 1
      ·
        ring_nf
      ·
        conv_rhs => rw [MulMul.eq.Mul_Mul.permute (a := s[k])]
        rw [DivMod_Mul.eq.ModDiv]
        rw [MulMul.eq.Mul_Mul.permute]
        rw [DivMod_Mul.eq.ModDiv]
    ·
      exact (h_rcond (h_iff.mp h_l)).elim
    ·
      rename_i h_rcond
      exact (h_l (h_iff.mpr h_rcond)).elim
    ·
      rfl


-- created on 2026-07-30
-- updated on 2026-12-31
