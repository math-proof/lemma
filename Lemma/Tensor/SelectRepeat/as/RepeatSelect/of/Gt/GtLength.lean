import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.DropEraseIdx.eq.Drop.of.Le
import Lemma.List.EraseIdxSet.eq.SetEraseIdx.of.Gt
import Lemma.List.GetEraseIdx.eq.Get_Add_1.of.Le.LtAdd_1Length
import Lemma.List.GetSet.eq.Get.of.Gt.GtLength
import Lemma.List.ProdDrop.eq.MulProdSDrop.of.Le
import Lemma.List.ProdDropSet__Mul_Get.eq.Mul_ProdDrop.of.Ge.GtLength
import Lemma.List.TakeSet.eq.Take.of.Ge
import Lemma.Nat.DivDiv.eq.Div_Mul
import Lemma.Nat.DivMod_Mul.eq.ModDiv
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Nat.Mod_Mul.eq.AddMul_Mod.of.Ne_0
import Lemma.Nat.Mul_Mul
import Lemma.Tensor.DataRepeat.as.FlattenMapSplitAtData
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetGetSlice.eq.Get.of.GtGet.GtLength
import Lemma.Vector.GetRepeat.eq.Get_Mod
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open List Nat Bool Tensor Vector Fin Set


/--
attribute generated:
- [path](?lemma=Tensor.SelectRepeat.as.RepeatSelect.of.Gt.GtLength)
- [cast](?lemma=Tensor.SelectRepeat.eq.Cast_RepeatSelect.of.Gt.GtLength)
-/
@[path, cast]
private lemma main
-- given
  (h_k : s.length > k)
  (h_d : k > d)
  (X : Tensor α s)
  (i : Fin s[d])
  (n : ℕ) :
-- imply
  (X.repeat ⟨k, h_k⟩ n).select ⟨d, by grind⟩ ⟨i, by grind⟩ ≃ (X.select ⟨d, by grind⟩ i).repeat ⟨k - 1, by grind⟩ n := by
-- proof
  have h_i := i.isLt
  have h_get_eraseIdx : (s.eraseIdx d)[k - 1]'(by grind) = s[k] := by
    rw [GetEraseIdx.eq.Get_Add_1.of.Le.LtAdd_1Length (by omega) (by omega)]
    simp [EqAddSub.of.Ge (show k ≥ 1 by omega)]
  apply SEq.of.SEqDataS.Eq
  ·
    simp [h_get_eraseIdx]
    rw [EraseIdxSet.eq.SetEraseIdx.of.Gt h_d]
  ·
    rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData]
    conv_rhs => rw [DataRepeat.eq.Cast_FlattenMapSplitAtData]
    have h_length_slice := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (s := s.set k (n * s[k])) (d := d) (i := i) (by grind) (by grind)
    simp at h_length_slice
    have h_prod_set := ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength (s := s.eraseIdx d) (i := k - 1) (by grind) n
    have h_d_length : d < s.length := by omega
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp [← h_length_slice]
    ·
      simp [h_prod_set]
    ·
      rw [h_get_eraseIdx] at h_prod_set
      simp [List.Vector.length]
      apply SEq.of.All_EqGetS.Eq.fin
      ·
        intro t
        have h_t := t.isLt
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        have h_q := q.isLt
        have h_r := r.isLt
        have h_d_lt_length := LengthSet.eq.Length s k (n * s[k]) ▸ h_k
        have h_d_lt_length := h_d.trans h_d_lt_length
        have := LengthSlice.eq.ProdTake.of.GtGet.GtLength (i := i) (d := d) (s := s.set k (n * s[k])) (by grind) (by grind)
        simp at this
        simp [this] at h_q
        let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
        simp [h_length_slice] at h_t
        rw [EraseIdxSet.eq.SetEraseIdx.of.Gt h_d] at h_t
        rw [h_prod_set] at h_t
        let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_t
        let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
        repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
        simp
        rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
        rw [GetRepeat.eq.Get_Mod.fin]
        repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
        simp [GetSet.eq.Get.of.Gt.GtLength h_d_length h_d]
        simp [DataSelect.eq.Cast_FlattenGetSliceSplitAtData]
        simp [DataRepeat.eq.Cast_FlattenMapSplitAtData]
        have h_length_slice := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (s := s) (d := d) (i := i) (by grind) (by grind)
        repeat rw [GetCast.eq.Get.of.Eq.fin]
        ·
          have h_prod_take := ProdTake.eq.MulProdTake.of.GtLength h_d_length
          simp [List.Vector.length]
          have h_lt : (↑q * s[d] + i) * ((s.set k (n * s[k])).drop (d + 1)).prod + ↑r < (s.take k).prod * (n * (s.drop k).prod) := by
            simp [ProdDropSet__Mul_Get.eq.Mul_ProdDrop.of.Ge.GtLength h_k (show k ≥ d + 1 by omega)] at ⊢ h_r
            conv_rhs => rw [Mul_Mul.eq.MulMul]
            conv_rhs => rw [MulMul.comm]
            simp
            rw [Prod.eq.MulProdS s (d + 1)]
            rw [MulMul.comm, MulMul.eq.Mul_Mul]
            apply AddMul.lt.Mul.of.Lt.Lt _ h_r
            rw [h_prod_take]
            apply AddMul.lt.Mul.of.Lt.Lt _ h_i
            rwa [TakeSet.eq.Take.of.Ge (show k ≥ d by omega)] at h_q
          let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
          let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
          have h_lt : ↑q' * ((s.eraseIdx d).drop (k - 1)).prod + ↑r' % ((s.eraseIdx d).drop (k - 1)).prod < (⟨↑i, ↑(s.take (d + 1)).prod, ↑s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod := by
            simp [h_length_slice]
            rw [Prod.eq.MulProdS (s.eraseIdx d) (k - 1)]
            apply AddMul.lt.Mul.of.Lt.Lt q'.isLt
            apply LtMod.of.Gt_0
            grind
          let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
          have h_qₑ := qₑ.isLt
          let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
          repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
          rw [GetGetSlice.eq.Get.of.GtGet.GtLength h_d_length h_i]
          simp [GetRepeat.eq.Get_Mod.fin]
          repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          apply congrArg
          simp
          simp [DropEraseIdx.eq.Drop.of.Le (show d ≤ k - 1 by omega)] at h_qₑ_div h_rₑ_mod h_q'_div h_r'_mod
          rw [EqAddSub.of.Ge (show k ≥ 1 by omega)] at h_qₑ_div h_rₑ_mod h_q'_div h_r'_mod
          simp [ProdDropSet__Mul_Get.eq.Mul_ProdDrop.of.Ge.GtLength h_k (show k ≥ d + 1 by omega)] at h_qₐ_div h_rₐ_mod h_q_div h_r_mod
          simp [ProdDrop.eq.MulProdSDrop.of.Le (show d + 1 ≤ k by omega) s] at *
          rw [Mod_Mul.eq.AddMul_Mod.of.Ne_0 (by grind)] at *
          rw [Mul_Mul.comm (a := n)] at h_qₐ_div h_rₐ_mod
          rw [Mul_Mul.eq.MulMul] at h_qₐ_div h_rₐ_mod
          simp [Div_Mul.eq.DivDiv.comm] at h_qₑ_div
          rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₐ_div h_qₑ_div
          simp at h_rₐ_mod
          rw [Mul_Mul.eq.MulMul] at h_r_mod
          simp [h_rₑ_mod, h_rₐ_mod, h_r'_mod, h_r_mod]
          simp [Add_Add.eq.AddAdd]
          rw [Mul_Mul.eq.MulMul]
          simp [AddMulS.eq.MulAdd]
          left
          simp [h_qₐ_div]
          simp [MulAdd.eq.AddMulS]
          simp [AddAdd.comm]
          rw [Div.eq.Zero.of.Lt (n := (s.drop k).prod)] at h_qₑ_div
          ·
            simp at h_qₑ_div
            simp [h_qₑ_div, h_q'_div, h_q_div]
            rw [DivDiv.eq.Div_Mul]
            rw [MulMul.comm (a := n)]
            simp [Mul_Mul.eq.MulMul]
            rw [MulMul.comm] at h_r_mod
            simp [h_r_mod]
            rw [DivMod_Mul.eq.ModDiv]
          ·
            apply LtMod.of.Ne_0
            grind
        ·
          simp [h_length_slice]
        ·
          simp [ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength h_k]
      ·
        simp
        rw [h_length_slice]
        rw [EraseIdxSet.eq.SetEraseIdx.of.Gt h_d]
        rw [h_prod_set]

@[path, cast]
private lemma ndarray
-- given
  (h_k : s.length > k)
  (h_d : k > d)
  (X : NDArray α s)
  (i : Fin s[d])
  (n : ℕ) :
-- imply
  (X.repeat ⟨k, h_k⟩ n).select ⟨d, by grind⟩ ⟨i, by grind⟩ ≃ (X.select ⟨d, by grind⟩ i).repeat ⟨k - 1, by grind⟩ n := by
-- proof
  have h_i := i.isLt
  have h_get_eraseIdx : (s.eraseIdx d)[k - 1]'(by grind) = s[k] := by
    rw [GetEraseIdx.eq.Get_Add_1.of.Le.LtAdd_1Length (by omega) (by omega)]
    simp [EqAddSub.of.Ge (show k ≥ 1 by omega)]
  have h_d_lt : d < s.length := by omega
  have h_n : (s.set k (n * s[k])).eraseIdx d = (s.eraseIdx d).set (k - 1) (n * (s.eraseIdx d)[k - 1]'(by rw [List.length_eraseIdx_of_lt h_d_lt]; omega)) := by
    simp [h_get_eraseIdx]
    rw [EraseIdxSet.eq.SetEraseIdx.of.Gt h_d]
  apply SEq.of.SEqDataS.Eq.ndarray
  · exact h_n
  ·
    have h_len1 : ((⟨i, ((s.set k (n * s[k])).take (d + 1)).prod, (s.set k (n * s[k]))[d]'(by simp; omega)⟩ : Slice).length ((s.set k (n * s[k])).take (d + 1)).prod * ((s.set k (n * s[k])).drop (d + 1)).prod) = ((s.set k (n * s[k])).eraseIdx d).prod :=
      MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := s.set k (n * s[k])) (d := d) (i := i) (by grind) (by grind)
    have h_prod1 : (s.set k (n * s[k])).prod = (s.take k).prod * (n * (s.drop k).prod) :=
      ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength (s := s) (i := k) h_k n
    have h_prod0 : ((s.eraseIdx d).set (k - 1) (n * (s.eraseIdx d)[k - 1]'(by rw [List.length_eraseIdx_of_lt h_d_lt]; omega))).prod = ((s.eraseIdx d).take (k - 1)).prod * (n * ((s.eraseIdx d).drop (k - 1)).prod) :=
      ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength (s := s.eraseIdx d) (i := k - 1) (by grind) n
    have h_len0 : ((⟨i, (s.take (d + 1)).prod, s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod) = (s.eraseIdx d).prod :=
      MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := s) (d := d) (i := i) (by grind) (by grind)
    apply SEq.of.All_EqGetS.Eq.fun (h_n := congrArg List.prod h_n)
    intro t
    have hcast : ∀ {m p : ℕ} (h : m = p) (v : Fin m → α),
        cast (congrArg (fun n => Fin n → α) h) v = v ∘ Fin.cast h.symm := by
      intro m p h v
      funext j
      simpa only [Function.comp_apply] using GetCast.eq.Get.of.Eq.fun h v j
    simp only [NDArray.select, NDArray.repeat, GetElem.fin]
    rw [GetCast.eq.Get.of.Eq.fun (h := h_len1)]
    rw [GetCast.eq.Get.of.Eq.fun (h := h_prod0.symm)]
    rw [hcast h_prod1.symm]
    rw [hcast h_len0]
    set F1 : Fin ((s.take k).prod * (n * (s.drop k).prod)) → α :=
      Function.flatten fun i => Function.repeat (Function.splitAt X.data k i) n
    set F0 : Fin ((⟨i, (s.take (d + 1)).prod, s[(⟨d, h_d_lt⟩ : Fin s.length)]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod) → α :=
      Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1)) ⟨i, (s.take (d + 1)).prod, s[(⟨d, h_d_lt⟩ : Fin s.length)]⟩)
    have h_d_lt1 : d < (s.set k (n * s[k])).length := by simp; omega
    let sl1 : Slice := ⟨i, ((s.set k (n * s.get ⟨k, h_k⟩)).take (d + 1)).prod, (s.set k (n * s.get ⟨k, h_k⟩)).get ⟨d, h_d_lt1⟩⟩
    let sl0 : Slice := ⟨i, (s.take (d + 1)).prod, s[(⟨d, h_d_lt⟩ : Fin s.length)]⟩
    let u := Fin.cast h_len1.symm t
    let v := Fin.cast h_prod0 (Fin.cast (congrArg List.prod h_n) t)
    change Function.flatten (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1) u =
      Function.flatten (fun i_1 => Function.repeat (Function.splitAt (F0 ∘ Fin.cast h_len0.symm) (k - 1) i_1) n) v
    let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul u.isLt
    have h_q := q.isLt
    have h_r := r.isLt
    let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
    let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul v.isLt
    let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
    have h_flat_l : Function.flatten (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1) u =
        (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1) q r := by
      change (Function.flatten (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1))[u] = _
      exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q) (j := r) (h_t := h_qr) _
    have h_flat_r : Function.flatten (fun i_1 => Function.repeat (Function.splitAt (F0 ∘ Fin.cast h_len0.symm) (k - 1) i_1) n) v =
        Function.repeat (Function.splitAt (F0 ∘ Fin.cast h_len0.symm) (k - 1) q') n r' := by
      change (Function.flatten (fun i_1 => Function.repeat (Function.splitAt (F0 ∘ Fin.cast h_len0.symm) (k - 1) i_1) n))[v] = _
      exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q') (j := r') (h_t := h_q'r') _
    rw [h_flat_l, h_flat_r]
    dsimp only [sl1]
    simp only [GetElem.getElem]
    have h_i1 : i.val < (s.set k (n * s[k]))[d] := by
      rwa [GetSet.eq.Get.of.Gt.GtLength h_d_lt h_d]
    have h_bound : ↑q * (s.set k (n * s[k]))[d] + ↑i < ((s.set k (n * s[k])).take (d + 1)).prod := by
      exact LtAddMul.of.Lt.Lt_Div.Dvd (Get.dvd.ProdTake.of.GtLength h_d_lt1) (by rwa [List.DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_d_lt1 (by grind), ← LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp h_d_lt1 h_i1]) h_i1
    have h_slice : (Function.getSliceFin (Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) sl1) q =
        Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1) ⟨↑q * (s.set k (n * s.get ⟨k, h_k⟩)).get ⟨d, h_d_lt1⟩ + ↑i, h_bound⟩ := by
      have h := GetGetSlice.eq.Get.of.GtGet.GtLength.fun (s := s.set k (n * s[k])) (d := d) (j := i.val) h_d_lt1 h_i1 (v := Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1)) (i := q)
      simp only [GetElem.getElem, sl1] at h ⊢
      exact h
    dsimp only [sl1] at h_slice
    rw [h_slice]
    have h_bound2 : (⟨↑q * (s.set k (n * s[k]))[d] + ↑i, h_bound⟩ : Fin ((s.set k (n * s[k])).take (d + 1)).prod) * ((s.set k (n * s[k])).drop (d + 1)).prod + ↑r < (s.set k (n * s[k])).prod := by
      rw [Prod.eq.MulProdS (s.set k (n * s[k])) (d + 1)]
      apply AddMul.lt.Mul
    have h_split_l : Function.splitAt (F1 ∘ Fin.cast h_prod1) (d + 1) ⟨↑q * (s.set k (n * s.get ⟨k, h_k⟩)).get ⟨d, h_d_lt1⟩ + ↑i, h_bound⟩ r =
        (F1 ∘ Fin.cast h_prod1) ⟨↑(⟨↑q * (s.set k (n * s[k]))[d] + ↑i, h_bound⟩ : Fin ((s.set k (n * s[k])).take (d + 1)).prod) * ((s.set k (n * s[k])).drop (d + 1)).prod + ↑r, h_bound2⟩ := by
      have h := GetSplitAt.eq.Get_AddMul_ProdDrop.fun (s := s.set k (n * s[k])) (d := d + 1) (v := F1 ∘ Fin.cast h_prod1) (i := ⟨↑q * (s.set k (n * s[k]))[d] + ↑i, h_bound⟩) (j := r)
      simp only [GetElem.getElem] at h ⊢
      exact h
    rw [h_split_l]
    rw [GetRepeat.eq.Get_Mod.fun (x := Function.splitAt (F0 ∘ Fin.cast h_len0.symm) (k - 1) q') (m := n) (k := r')]
    have h_pos2 : 0 < ((s.eraseIdx d).drop (k - 1)).prod := by
      by_contra h
      have h0 : ((s.eraseIdx d).drop (k - 1)).prod = 0 := by omega
      have h := r'.isLt
      simp [h0] at h
    have h_bound3 : q' * ((s.eraseIdx d).drop (k - 1)).prod + ↑(⟨↑r' % ((s.eraseIdx d).drop (k - 1)).prod, Nat.mod_lt _ h_pos2⟩ : Fin ((s.eraseIdx d).drop (k - 1)).prod) < (s.eraseIdx d).prod := by
      rw [Prod.eq.MulProdS (s.eraseIdx d) (k - 1)]
      apply AddMul.lt.Mul
    have h_split_r : Function.splitAt (F0 ∘ Fin.cast h_len0.symm) (k - 1) q' ⟨↑r' % ((s.eraseIdx d).drop (k - 1)).prod, Nat.mod_lt _ h_pos2⟩ =
        (F0 ∘ Fin.cast h_len0.symm) ⟨↑q' * ((s.eraseIdx d).drop (k - 1)).prod + ↑(⟨↑r' % ((s.eraseIdx d).drop (k - 1)).prod, Nat.mod_lt _ h_pos2⟩ : Fin ((s.eraseIdx d).drop (k - 1)).prod), h_bound3⟩ := by
      have h := GetSplitAt.eq.Get_AddMul_ProdDrop.fun (s := s.eraseIdx d) (d := k - 1) (v := F0 ∘ Fin.cast h_len0.symm) (i := q') (j := ⟨↑r' % ((s.eraseIdx d).drop (k - 1)).prod, Nat.mod_lt _ h_pos2⟩)
      simp only [GetElem.getElem] at h ⊢
      exact h
    rw [h_split_r]
    simp only [Function.comp_apply]
    have h_lt1 : (↑q * (s.set k (n * s[k]))[d] + ↑i) * ((s.set k (n * s[k])).drop (d + 1)).prod + ↑r < (s.take k).prod * (n * (s.drop k).prod) := by
      rw [← h_prod1, Prod.eq.MulProdS (s.set k (n * s[k])) (d + 1)]
      exact AddMul.lt.Mul (⟨↑q * (s.set k (n * s[k]))[d] + ↑i, h_bound⟩ : Fin ((s.set k (n * s[k])).take (d + 1)).prod) r
    let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_lt1
    let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
    have h_lt2 : ↑q' * ((s.eraseIdx d).drop (k - 1)).prod + ↑r' % ((s.eraseIdx d).drop (k - 1)).prod < (⟨i, (s.take (d + 1)).prod, s[(⟨d, h_d_lt⟩ : Fin s.length)]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod := by
      simp only [GetElem.getElem] at h_len0 ⊢
      rw [h_len0, Prod.eq.MulProdS (s.eraseIdx d) (k - 1)]
      exact AddMul.lt.Mul.of.Lt q'.isLt ⟨↑r' % ((s.eraseIdx d).drop (k - 1)).prod, Nat.mod_lt _ h_pos2⟩
    let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_lt2
    have h_qₑ := qₑ.isLt
    let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
    have h_flat1 : F1 (Fin.cast h_prod1 ⟨(↑q * (s.set k (n * s[k]))[d] + ↑i) * ((s.set k (n * s[k])).drop (d + 1)).prod + ↑r, h_bound2⟩) =
        Function.repeat (Function.splitAt X.data k qₐ) n rₐ := by
      change (Function.flatten fun j => Function.repeat (Function.splitAt X.data k j) n)[Fin.cast h_prod1 ⟨(↑q * (s.set k (n * s[k]))[d] + ↑i) * ((s.set k (n * s[k])).drop (d + 1)).prod + ↑r, h_bound2⟩] = _
      exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := qₐ) (j := rₐ) (h_t := h_qₐrₐ) _
    have h_flat2 : F0 (Fin.cast h_len0.symm ⟨↑q' * ((s.eraseIdx d).drop (k - 1)).prod + ↑r' % ((s.eraseIdx d).drop (k - 1)).prod, h_bound3⟩) =
        (Function.getSliceFin (Function.splitAt X.data (d + 1)) sl0) qₑ rₑ := by
      change (Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1)) sl0))[Fin.cast h_len0.symm ⟨↑q' * ((s.eraseIdx d).drop (k - 1)).prod + ↑r' % ((s.eraseIdx d).drop (k - 1)).prod, h_bound3⟩] = _
      exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := qₑ) (j := rₑ) (h_t := h_qₑrₑ) _
    rw [h_flat1, h_flat2]
    rw [GetRepeat.eq.Get_Mod.fun (x := Function.splitAt X.data k qₐ) (m := n) (k := rₐ)]
    have h_pos_k : 0 < (s.drop k).prod := by
      by_contra h
      have h0 : (s.drop k).prod = 0 := by omega
      have h := rₐ.isLt
      simp [h0] at h
    let jk : Fin (s.drop k).prod := ⟨↑rₐ % (s.drop k).prod, Nat.mod_lt _ h_pos_k⟩
    have h_bound4 : qₐ * (s.drop k).prod + ↑jk < s.prod := by
      rw [Prod.eq.MulProdS s k]
      apply AddMul.lt.Mul
    have h_split_l2 : Function.splitAt X.data k qₐ jk =
        X.data ⟨↑qₐ * (s.drop k).prod + ↑jk, h_bound4⟩ := by
      have h := GetSplitAt.eq.Get_AddMul_ProdDrop.fun (s := s) (d := k) (v := X.data) (i := qₐ) (j := jk)
      simp only [GetElem.getElem] at h ⊢
      exact h
    change Function.splitAt X.data k qₐ jk = _
    rw [h_split_l2]
    have h_bound5 : ↑qₑ * s[d] + ↑i < (s.take (d + 1)).prod := by
      exact LtAddMul.of.Lt.Lt_Div.Dvd (Get.dvd.ProdTake.of.GtLength h_d_lt) (by rwa [List.DivProdTake.eq.ProdTake.of.Ne_0.GtLength h_d_lt (by grind), ← LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp (s := s) (d := d) (i := i.val) h_d_lt h_i]) h_i
    have h_slice_r : (Function.getSliceFin (Function.splitAt X.data (d + 1)) sl0) qₑ =
        Function.splitAt X.data (d + 1) ⟨↑qₑ * s[d] + ↑i, h_bound5⟩ := by
      have h := GetGetSlice.eq.Get.of.GtGet.GtLength.fun (s := s) (d := d) (j := i.val) h_d_lt h_i (v := Function.splitAt X.data (d + 1)) (i := qₑ)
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
    simp only [jk]
    dsimp only [u, v] at *
    have h_s1d : (s.set k (n * s[k]))[d] = s[d] := GetSet.eq.Get.of.Gt.GtLength h_d_lt h_d (n * s[k])
    simp [h_s1d] at *
    simp [DropEraseIdx.eq.Drop.of.Le (show d ≤ k - 1 by omega)] at h_qₑ_div h_rₑ_mod h_q'_div h_r'_mod
    rw [EqAddSub.of.Ge (show k ≥ 1 by omega)] at h_qₑ_div h_rₑ_mod h_q'_div h_r'_mod
    simp [ProdDropSet__Mul_Get.eq.Mul_ProdDrop.of.Ge.GtLength h_k (show k ≥ d + 1 by omega)] at h_qₐ_div h_rₐ_mod h_q_div h_r_mod
    simp [ProdDrop.eq.MulProdSDrop.of.Le (show d + 1 ≤ k by omega) s] at *
    rw [Mod_Mul.eq.AddMul_Mod.of.Ne_0 (by grind)] at *
    rw [Mul_Mul.comm (a := n)] at h_qₐ_div h_rₐ_mod
    rw [Mul_Mul.eq.MulMul] at h_qₐ_div h_rₐ_mod
    simp [Div_Mul.eq.DivDiv.comm] at h_qₑ_div
    rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₐ_div h_qₑ_div
    simp at h_rₐ_mod
    rw [Mul_Mul.eq.MulMul] at h_r_mod
    simp [h_rₑ_mod, h_rₐ_mod, h_r'_mod, h_r_mod]
    simp [Add_Add.eq.AddAdd]
    rw [Mul_Mul.eq.MulMul]
    simp [AddMulS.eq.MulAdd]
    left
    simp [h_qₐ_div]
    simp [MulAdd.eq.AddMulS]
    simp [AddAdd.comm]
    rw [Div.eq.Zero.of.Lt (n := (s.drop k).prod)] at h_qₑ_div
    ·
      simp at h_qₑ_div
      simp [h_qₑ_div, h_q'_div, h_q_div]
      rw [DivDiv.eq.Div_Mul]
      rw [MulMul.comm (a := n)]
      simp [Mul_Mul.eq.MulMul]
      rw [MulMul.comm] at h_r_mod
      simp [h_r_mod]
      rw [DivMod_Mul.eq.ModDiv]
    ·
      apply LtMod.of.Ne_0
      grind


-- created on 2025-11-22
-- updated on 2026-12-19
