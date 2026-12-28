import Lemma.Finset.Sum.of.All_Eq.Eq
import Lemma.List.DropEraseIdx.eq.AppendDropTake.of.Ge
import Lemma.List.DropEraseIdx.eq.Drop.of.Lt
import Lemma.List.EraseIdxEraseIdx.of.Gt.GtLength
import Lemma.List.EraseIdxTake.eq.Take
import Lemma.List.GetEraseIdx.eq.Get.of.Lt.GtLength
import Lemma.List.MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength
import Lemma.List.ProdDropTake.eq.MulProdDropTake.of.Gt.GtLength
import Lemma.List.ProdEraseIdx.eq.MulProdS.of.Lt
import Lemma.List.TakeEraseIdx.eq.Take.of.Gt
import Lemma.Nat.Mod_Mul.eq.AddMul_Mod.of.Lt
import Lemma.Nat.ValCast.eq.Val.of.Eq
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.DataSum.eq.Sum_DataSelect
import Lemma.Vector.GetSum.eq.Sum_Get
open Bool Finset List Nat Tensor Vector Fin Set
set_option maxHeartbeats 500000


private lemma indices_addMul
  {m n : ℕ}
  {j : Fin n}
-- given
  (q : Fin ((⟨j, m * n, n⟩ : Slice).length (m * n))) :
-- imply
  ((⟨j, m * n, n⟩ : Slice).indices (m * n) q).val = q.val * n + j.val :=
-- proof
  GetIndices.eq.AddMul.fun (m := m) (n := n)
    ⟨q.val, Nat.lt_of_lt_of_eq q.isLt (EqLengthSlice_Mul j m)⟩ j

private lemma indices_val_congr
  {n : ℕ}
  {a a' : Slice}
-- given
  (h : a = a')
  (q : Fin (a.length n)) :
-- imply
  (a.indices n q).val = (a'.indices n ⟨q.val, Nat.lt_of_lt_of_eq q.isLt (congrArg (fun s : Slice => s.length n) h)⟩).val := by
-- proof
  subst h
  rfl

private lemma indices_stop
  {m n n_stop : ℕ}
  {j : Fin n}
-- given
  (h_stop : n_stop = m * n)
  (u : Fin ((⟨j.val, n_stop, n⟩ : Slice).length n_stop)) :
-- imply
  ((⟨j.val, n_stop, n⟩ : Slice).indices n_stop u).val = u.val * n + j.val := by
-- proof
  subst h_stop
  exact indices_addMul u

private lemma select_sum_index
  {n_suf n_mid n_d n_k q r j t i : ℕ}
-- given
  (h_i : i < n_d)
  (h_r : r < n_suf)
  (h_t : t = q * n_suf + r) :
-- imply
  (r + n_suf * (q * n_d + i)) % (n_mid * (n_d * n_suf)) + n_mid * (n_d * n_suf) * ((r + n_suf * (q * n_d + i)) / (n_mid * (n_d * n_suf)) * n_k + j) =
    (t % (n_mid * n_suf) + n_mid * n_suf * (t / (n_mid * n_suf) * n_k + j)) % n_suf + n_suf * ((t % (n_mid * n_suf) + n_mid * n_suf * (t / (n_mid * n_suf) * n_k + j)) / n_suf * n_d + i) := by
-- proof
  subst h_t
  have h_suf_pos : 0 < n_suf := Nat.lt_of_le_of_lt (Nat.zero_le r) h_r
  have h_d_pos : 0 < n_d := Nat.lt_of_le_of_lt (Nat.zero_le i) h_i
  if h_mid : n_mid = 0 then
    subst h_mid
    simp
    rw [Nat.mod_eq_of_lt h_r]
    have h_div : (q * n_suf + r) / n_suf = q := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ h_suf_pos, Nat.div_eq_of_lt h_r, Nat.zero_add]
    simp [h_div]
  else
    have h_mid_pos : 0 < n_mid := Nat.pos_of_ne_zero h_mid
    have h_ms_pos : 0 < n_mid * n_suf := Nat.mul_pos h_mid_pos h_suf_pos
    have h_mds_pos : 0 < n_mid * (n_d * n_suf) :=
      Nat.mul_pos h_mid_pos (Nat.mul_pos h_d_pos h_suf_pos)
    have h_q_decomp : q = n_mid * (q / n_mid) + q % n_mid := (Nat.div_add_mod q n_mid).symm
    have h_lo : q % n_mid * n_suf + r < n_mid * n_suf := by
      have h_mod : q % n_mid < n_mid := Nat.mod_lt _ h_mid_pos
      have : q % n_mid + 1 ≤ n_mid := Nat.succ_le_of_lt h_mod
      calc
        _ < q % n_mid * n_suf + n_suf := Nat.add_lt_add_left h_r _
        _ = (q % n_mid + 1) * n_suf := by ring
        _ ≤ n_mid * n_suf := Nat.mul_le_mul_right _ this
    have h_t_mod_ms : (q * n_suf + r) % (n_mid * n_suf) = q % n_mid * n_suf + r := by
      have h_eq : q * n_suf + r = q % n_mid * n_suf + r + n_mid * n_suf * (q / n_mid) := calc
        _ = (n_mid * (q / n_mid) + q % n_mid) * n_suf + r := by rw [← h_q_decomp]
        _ = q % n_mid * n_suf + r + n_mid * n_suf * (q / n_mid) := by ring
      rw [h_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h_lo]
    have h_t_div_ms : (q * n_suf + r) / (n_mid * n_suf) = q / n_mid := by
      have h_eq : q * n_suf + r = q % n_mid * n_suf + r + n_mid * n_suf * (q / n_mid) := calc
        _ = (n_mid * (q / n_mid) + q % n_mid) * n_suf + r := by rw [← h_q_decomp]
        _ = q % n_mid * n_suf + r + n_mid * n_suf * (q / n_mid) := by ring
      rw [h_eq, Nat.add_mul_div_left _ _ h_ms_pos, Nat.div_eq_of_lt h_lo, Nat.zero_add]
    rw [h_t_mod_ms, h_t_div_ms]
    have h_inner :
      q % n_mid * n_suf + r + n_mid * n_suf * (q / n_mid * n_k + j) =
        r + n_suf * (q % n_mid + n_mid * (q / n_mid * n_k + j)) := by
      ring
    rw [h_inner]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h_r]
    rw [Nat.add_mul_div_left _ _ h_suf_pos, Nat.div_eq_of_lt h_r, Nat.zero_add]
    have h_loL : r + n_suf * (q % n_mid * n_d + i) < n_mid * (n_d * n_suf) := by
      have h_mod : q % n_mid < n_mid := Nat.mod_lt _ h_mid_pos
      have h_i' : i + 1 ≤ n_d := Nat.succ_le_of_lt h_i
      have h_q' : q % n_mid + 1 ≤ n_mid := Nat.succ_le_of_lt h_mod
      calc
        _ < n_suf + n_suf * (q % n_mid * n_d + i) := Nat.add_lt_add_right h_r _
        _ = n_suf * (q % n_mid * n_d + i + 1) := by ring
        _ ≤ n_suf * (q % n_mid * n_d + n_d) := Nat.mul_le_mul_left _ (Nat.add_le_add_left h_i' _)
        _ = n_suf * ((q % n_mid + 1) * n_d) := by ring
        _ ≤ n_suf * (n_mid * n_d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h_q')
        _ = n_mid * (n_d * n_suf) := by ring
    have h_idx :
      r + n_suf * (q * n_d + i) =
        r + n_suf * (q % n_mid * n_d + i) + n_mid * (n_d * n_suf) * (q / n_mid) :=
      calc
        _ = r + n_suf * ((n_mid * (q / n_mid) + q % n_mid) * n_d + i) := by rw [← h_q_decomp]
        _ = r + n_suf * (q % n_mid * n_d + i) + n_mid * (n_d * n_suf) * (q / n_mid) := by ring
    have h_idx_mod :
      (r + n_suf * (q * n_d + i)) % (n_mid * (n_d * n_suf)) =
        r + n_suf * (q % n_mid * n_d + i) := by
      rw [h_idx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h_loL]
    have h_idx_div :
      (r + n_suf * (q * n_d + i)) / (n_mid * (n_d * n_suf)) = q / n_mid := by
      rw [h_idx, Nat.add_mul_div_left _ _ h_mds_pos, Nat.div_eq_of_lt h_loL, Nat.zero_add]
    rw [h_idx_mod, h_idx_div]
    ring

/--
attribute generated:
- [path](?lemma=Tensor.SelectSum.as.SumSelect.of.Lt)
- [comm](?lemma=Tensor.SumSelect.as.SelectSum.of.Lt)
-/
@[path, comm]
private lemma main
  [AddCommMonoid α]
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_k : k < d)
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (X.sum k).select ⟨d - 1, by grind⟩ ⟨i, by grind⟩ ≃ (X.select d i).sum k := by
-- proof
  have h_d := d.isLt
  have h_k_length := h_k.trans h_d
  have h_i : i < s[d] := i.isLt
  apply SEq.of.SEqDataS.Eq
  ·
    rwa [← EraseIdxEraseIdx.of.Gt.GtLength h_k_length]
  ·
    rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
    apply SEqCast.of.SEq.Eq
    ·
      simp
      rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength]
      grind
    ·
      rw [DataSum.eq.Sum_DataSelect (X.select d i) ⟨k, by grind⟩]
      apply SEq.of.All_EqGetS.Eq.fin
      ·
        intro t
        have h_t := t.isLt
        simp
        let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_t
        let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
        have h_q' := q'.isLt
        simp at h_q'
        have h_i_lt : ↑i < (s.eraseIdx k)[↑d - 1]'(by grind) := by
          rw [GetEraseIdx.eq.Get.of.Lt.GtLength h_d h_k]
          grind
        rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength (by grind) h_i_lt] at h_q'
        have h_r' := r'.isLt
        simp [DropEraseIdx.eq.Drop.of.Le (show k ≤ d - 1 + 1 by omega)] at h_r'
        rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
        rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
        rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
        rw [GetSum.eq.Sum_Get.fin]
        simp [GetEraseIdx.eq.Get.of.Lt.GtLength h_d h_k]
        simp [DropEraseIdx.eq.Drop.of.Le (show k ≤ d - 1 + 1 by omega)]
        simp [EqAddSub.of.Ge (show d.val ≥ 1 by omega)] at h_r' h_q'_div h_r'_mod ⊢
        rw [DataSum.eq.Sum_DataSelect X ⟨k, h_k_length⟩]
        rw [GetSum.eq.Sum_Get.fin]
        have h_cast := (GetEraseIdx.eq.Get.of.Gt.GtLength h_d h_k).symm
        apply @Finset.Sum.of.All_Eq.Eq (h_n := h_cast)
        intro j
        have h_j := j.isLt
        rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
        rw [GetCast.eq.Get.of.Eq.fin]
        ·
          simp
          rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
          rw [GetCast.eq.Get.of.Eq.fin]
          ·
            simp
            simp at h_t
            rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (by grind) (by omega)] at h_t
            have h_lt : t < (⟨↑↑(cast (congrArg Fin h_cast) j), ↑((s.eraseIdx ↑d).take (k + 1)).prod, (s.eraseIdx ↑d)[k]'(by grind)⟩ : Slice).length ((s.eraseIdx ↑d).take (k + 1)).prod * ((s.eraseIdx ↑d).drop (k + 1)).prod := by
              simp
              rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength]
              rwa [EraseIdxEraseIdx.of.Gt.GtLength (by omega) (by omega)]
              grind
            let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_lt
            have h_q := q.isLt
            have h_r := r.isLt
            simp at h_q
            rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength (by grind) (by grind)] at h_q
            let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
            have h_lt : (↑q' * s[d] + ↑i) * (s.drop (↑d + 1)).prod + ↑r' < (⟨↑↑j, ↑(s.take (k + 1)).prod, ↑s[k]⟩ : Slice).length (s.take (k + 1)).prod * (s.drop (k + 1)).prod := by
              simp
              rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength _ h_j]
              rw [ProdEraseIdx.eq.MulProdS]
              rw [ProdDrop.eq.MulProdSDrop.of.Le (show k + 1 ≤ d + 1 by omega)]
              rw [Mul_Mul.eq.MulMul]
              apply AddMul.lt.Mul.of.Lt.Lt
              ·
                rw [ProdDropTake.eq.MulProdDropTake.of.Gt.GtLength h_d h_k]
                rw [Mul_Mul.eq.MulMul]
                apply AddMul.lt.Mul.of.Lt.Lt _ i.isLt
                rw [TakeEraseIdx.eq.EraseIdxTake.of.Le (show k ≤ d - 1 by omega)] at h_q'
                simp [EqAddSub.of.Ge (show d.val ≥ 1 by omega)] at h_q'
                rw [ProdEraseIdx.eq.MulProdS] at h_q'
                rwa [TakeTake.eq.Take.of.Gt h_k] at h_q'
              ·
                exact h_r'
            let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
            have h_qₑ := qₑ.isLt
            simp at h_qₑ
            rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength (by grind) (by grind)] at h_qₑ
            let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
            rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
            rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := qₑ) (j := rₑ)]
            ·
              rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
              rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
              rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
              repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
              rw [GetCast.eq.Get.of.Eq.fin]
              ·
                simp [h_cast.symm]
                simp [Nat.ValCast.eq.Val.of.Eq h_cast]
                simp [DropEraseIdx.eq.AppendDropTake.of.Ge h_k]
                let h_lt : (↑q * s[k] + ↑j) * (((s.take ↑d).drop (k + 1)).prod * (s.drop (↑d + 1)).prod) + ↑r < (⟨↑↑i, ↑(s.take (↑d + 1)).prod, ↑s[d]⟩ : Slice).length (s.take (↑d + 1)).prod * (s.drop (↑d + 1)).prod := by
                  simp
                  rw [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength d.isLt i.isLt]
                  rw [ProdEraseIdx.eq.MulProdS.of.Lt (show d < d.val + 1 by omega)]
                  rw [EraseIdxTake.eq.Take]
                  rw [ProdTake.eq.Mul_ProdDropTake.of.Ge h_k]
                  rw [MulMul.eq.Mul_Mul]
                  apply AddMul.lt.Mul.of.Lt.Lt
                  ·
                    rw [ProdTake.eq.MulProdTake.of.GtLength h_k_length]
                    rw [TakeEraseIdx.eq.Take.of.Gt h_k] at h_q
                    apply AddMul.lt.Mul.of.Lt.Lt h_q h_j
                  ·
                    simp [DropEraseIdx.eq.AppendDropTake.of.Ge h_k] at h_r
                    exact h_r
                let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
                have h_qₐ := qₐ.isLt
                simp at h_qₐ
                have := LengthSlice.eq.ProdTake.of.GtGet.GtLength d.isLt i.isLt
                simp at this
                simp [this] at h_qₐ
                let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
                rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
                rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
                rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                apply congrArg
                simp [ProdDrop.eq.MulProdSDrop.of.Le (show k + 1 ≤ d + 1 by omega) s] at ⊢ h_qₑ_div h_rₑ_mod
                rw [ProdDropTake.eq.MulProdDropTake.of.Gt.GtLength h_d h_k] at ⊢ h_qₑ_div h_rₑ_mod
                repeat rw [Div_Mul.eq.DivDiv.comm] at h_qₑ_div
                rw [DivAddMul.eq.Add_Div.of.Ne_0 (by grind)] at h_qₑ_div
                rw [AddAdd.eq.Add_Add] at h_qₑ_div
                rw [DivAddMul.eq.Add_Div.of.Ne_0 (by grind)] at h_qₑ_div
                repeat rw [Mod_Mul.eq.AddMul_Mod.of.Lt (by assumption)] at h_rₑ_mod
                simp [h_rₑ_mod]
                repeat rw [MulAdd.eq.AddMulS]
                repeat rw [Add_Add.eq.AddAdd]
                rw [AddAdd.eq.Add_Add.comm]
                conv_rhs => rw [AddAdd.eq.Add_Add.comm]
                rw [AddAdd.eq.Add_Add]
                rw [Nat.Mul_Mul.eq.MulMul] at h_qₐ_div h_rₐ_mod
                rw [DivAddMul.eq.Add_Div.of.Ne_0 (by grind)] at h_qₐ_div
                simp at h_rₐ_mod
                simp [h_rₐ_mod]
                simp [DropEraseIdx.eq.AppendDropTake.of.Ge h_k] at h_q_div h_r_mod
                rw [DropEraseIdx.eq.Drop.of.Lt h_k] at h_q'_div h_r'_mod
                simp [h_r_mod, h_r'_mod]
                rw [Nat.AddMulS.eq.MulAdd]
                rw [Nat.Mul_Mul.eq.MulMul]
                simp [h_qₐ_div]
                repeat rw [MulAdd.eq.AddMulS]
                rw [Nat.AddAdd.eq.Add_Add.comm]
                conv_rhs => rw [Nat.AddAdd.eq.Add_Add.comm]
                simp [h_q_div, h_r_mod]
                simp [h_qₑ_div]
                simp [h_q'_div, h_r'_mod]
                erw [Div.eq.Zero.of.Lt h_i]
                simp [Nat.DivDiv.eq.Div_Mul.comm]
                rw [DivMod_Mul.eq.ModDiv.comm]
                ring
              ·
                convert MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength d.isLt i.isLt using 2; simp
            ·
              exact h_qₑrₑ
          ·
            simp
            rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength]
            grind
        ·
          simp
          rwa [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength]
      ·
        simp
        rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (by grind)]
        rwa [← EraseIdxEraseIdx.of.Gt.GtLength (by omega)]
        grind

@[path, comm]
private lemma ndarray
  [AddCommMonoid α]
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_k : k < d)
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  (X.sum k).select ⟨d - 1, by grind⟩ ⟨i, by grind⟩ ≃ (X.select d i).sum k := by
-- proof
  have h_d := d.isLt
  have h_k_length := h_k.trans h_d
  have h_i : i < s[d] := i.isLt
  apply SEq.of.SEqDataS.Eq.ndarray
  ·
    rwa [← EraseIdxEraseIdx.of.Gt.GtLength h_k_length]
  ·
    have h_d1_len : d.val - 1 < (s.eraseIdx k).length := by
      simp [List.length_eraseIdx, h_k_length]
      omega
    have h_get_d : (s.eraseIdx k)[d.val - 1]'h_d1_len = s[d] :=
      GetEraseIdx.eq.Get.of.Lt.GtLength h_d h_k
    have h_lenL :=
      MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp
        (s := s.eraseIdx k) (d := d.val - 1) (i := i.val) h_d1_len
        (by simp [h_get_d])
    apply SEq.of.All_EqGetS.Eq.fun
      (congrArg List.prod (by rwa [← EraseIdxEraseIdx.of.Gt.GtLength h_k_length]))
    intro t
    have h_t := t.isLt
    have h_k_sel : k < (s.eraseIdx ↑d).length := by
      simp [List.length_eraseIdx, h_d]
      omega
    rw [DataSum.eq.Sum_DataSelect.ndarray (X.select d i) ⟨k, h_k_sel⟩]
    rw [GetSum.eq.Sum_Get.fun]
    conv_lhs =>
      unfold NDArray.select
      dsimp
      erw [GetCast.eq.Get.of.Eq.fun (h := h_lenL)]
      rw [DataSum.eq.Sum_DataSelect.ndarray X ⟨k, h_k_length⟩]
    have h_tL : (Fin.cast h_lenL.symm t).val <
        (⟨i.val, ((s.eraseIdx k).take (d.val - 1 + 1)).prod, (s.eraseIdx k)[d.val - 1]'h_d1_len⟩ : Slice).length
          ((s.eraseIdx k).take (d.val - 1 + 1)).prod *
        ((s.eraseIdx k).drop (d.val - 1 + 1)).prod := by
      simp only [Fin.val_cast]
      exact Nat.lt_of_lt_of_eq h_t h_lenL.symm
    let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_tL
    change
      (Function.flatten
        (Function.getSliceFin (Function.splitAt (∑ x, (X.select ⟨k, h_k_length⟩ x).data) (d.val - 1 + 1))
          ⟨i.val, ((s.eraseIdx k).take (d.val - 1 + 1)).prod, (s.eraseIdx k)[d.val - 1]'h_d1_len⟩))[Fin.cast h_lenL.symm t] =
        ∑ x, ((X.select d i).select ⟨k, h_k_sel⟩ x).data
          (Fin.cast (congrArg List.prod (by rw [← EraseIdxEraseIdx.of.Gt.GtLength h_k_length (by omega)])) t)
    have h_flat :=
      GetFlatten.eq.Get.of.Eq_AddMul.fun
        (t := (Fin.cast h_lenL.symm t).val) (i := q) (j := r) h_qr
        (Function.getSliceFin
          (Function.splitAt (∑ x, (X.select ⟨k, h_k_length⟩ x).data) (d.val - 1 + 1))
          ⟨i.val, ((s.eraseIdx k).take (d.val - 1 + 1)).prod, (s.eraseIdx k)[d.val - 1]'h_d1_len⟩)
    have h_flat' :
      Function.flatten
        (Function.getSliceFin
          (Function.splitAt (∑ x, (X.select ⟨k, h_k_length⟩ x).data) (d.val - 1 + 1))
          ⟨i.val, ((s.eraseIdx k).take (d.val - 1 + 1)).prod, (s.eraseIdx k)[d.val - 1]'h_d1_len⟩)
        (Fin.cast h_lenL.symm t) =
      Function.getSliceFin
        (Function.splitAt (∑ x, (X.select ⟨k, h_k_length⟩ x).data) (d.val - 1 + 1))
        ⟨i.val, ((s.eraseIdx k).take (d.val - 1 + 1)).prod, (s.eraseIdx k)[d.val - 1]'h_d1_len⟩
        q r := by
      have h_idx : Fin.cast h_lenL.symm t = ⟨t.val, by simpa [Fin.val_cast] using h_tL⟩ := Fin.ext (by simp)
      simpa [GetElem.fin, h_idx] using h_flat
    simp only [GetElem.fin]
    rw [h_flat']
    have h_i_lt : i.val < (s.eraseIdx k)[d.val - 1]'h_d1_len := by
      rwa [GetEraseIdx.eq.Get.of.Lt.GtLength h_d h_k]
    have h_slice :=
      GetGetSlice.eq.Get.of.GtGet.GtLength.fun
        (s := s.eraseIdx k) (d := d.val - 1) (j := i.val) h_d1_len h_i_lt
        (v := Function.splitAt (∑ x, (X.select ⟨k, h_k_length⟩ x).data) (d.val - 1 + 1))
        (i := q)
    simp only [GetElem.getElem] at h_slice
    erw [h_slice]
    unfold Function.splitAt
    rw [Finset.sum_apply]
    apply @Finset.Sum.of.All_Eq.Eq
      (h_n := (GetEraseIdx.eq.Get.of.Gt.GtLength h_d h_k).symm)
    intro j
    have h_j : j.val < s[k] := j.isLt
    have h_len_kj :=
      MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := s) (d := k) (i := j.val) h_k_length h_j
    have h_len_di :=
      MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := s) (d := d.val) (i := i.val) d.isLt i.isLt
    have h_axis : (s.eraseIdx ↑d)[k]'h_k_sel = s[k] :=
      GetEraseIdx.eq.Get.of.Gt.GtLength h_d h_k
    have h_j' : (cast (congrArg Fin h_axis.symm) j).val < (s.eraseIdx ↑d)[k]'h_k_sel := by
      have h_val : (cast (congrArg Fin h_axis.symm) j).val = j.val :=
        Nat.ValCast.eq.Val.of.Eq h_axis.symm j
      rwa [h_val, h_axis]
    have h_len_sel :=
      MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp
        (s := s.eraseIdx ↑d) (d := k) (i := (cast (congrArg Fin h_axis.symm) j).val) h_k_sel h_j'
    unfold NDArray.select
    dsimp
    erw [GetCast.eq.Get.of.Eq.fun (h := h_len_kj)]
    erw [GetCast.eq.Get.of.Eq.fun (h := h_len_sel)]
    unfold Function.flatten Function.getSliceFin Function.splitAt
    erw [GetCast.eq.Get.of.Eq.fun (h := h_len_di)]
    apply congrArg X.data
    ext
    simp only [finProdFinEquiv_symm_apply]
    have h_dpos : 0 < d.val := Nat.zero_lt_of_lt h_k
    have h_d1 : d.val - 1 + 1 = d.val := Nat.sub_add_cancel (Nat.succ_le_of_lt h_dpos)
    have h_take_k : (s.take (k + 1)).prod = (s.take k).prod * s[k] :=
      List.prod_take_succ s k h_k_length
    have h_take_d : (s.take (d.val + 1)).prod = (s.take d.val).prod * s[d] :=
      List.prod_take_succ s d.val d.isLt
    have h_take_sel : ((s.eraseIdx ↑d).take (k + 1)).prod =
        ((s.eraseIdx ↑d).take k).prod * (s.eraseIdx ↑d)[k]'h_k_sel :=
      List.prod_take_succ (s.eraseIdx ↑d) k h_k_sel
    have h_slice_k :
      (⟨(cast (congrArg Fin h_axis.symm) j).val, ((s.eraseIdx ↑d).take (k + 1)).prod, (s.eraseIdx ↑d)[k]'h_k_sel⟩ : Slice) =
        ⟨j.val, ((s.eraseIdx ↑d).take (k + 1)).prod, s[k]⟩ := by
      have h_val : (cast (congrArg Fin h_axis.symm) j).val = j.val :=
        Nat.ValCast.eq.Val.of.Eq h_axis.symm j
      simp [h_val, h_axis]
    have h_idx_k (u : Fin ((⟨j.val, (s.take (k + 1)).prod, s[k]⟩ : Slice).length (s.take (k + 1)).prod)) :
      ((⟨j.val, (s.take (k + 1)).prod, s[k]⟩ : Slice).indices (s.take (k + 1)).prod u).val =
        u.val * s[k] + j.val :=
      indices_stop h_take_k u
    have h_idx_d (u : Fin ((⟨i.val, (s.take (d.val + 1)).prod, s[d]⟩ : Slice).length (s.take (d.val + 1)).prod)) :
      ((⟨i.val, (s.take (d.val + 1)).prod, s[d]⟩ : Slice).indices (s.take (d.val + 1)).prod u).val =
        u.val * s[d] + i.val :=
      indices_stop h_take_d u
    have h_idx_sel (u : Fin ((⟨(cast (congrArg Fin h_axis.symm) j).val, ((s.eraseIdx ↑d).take (k + 1)).prod, (s.eraseIdx ↑d)[k]'h_k_sel⟩ : Slice).length ((s.eraseIdx ↑d).take (k + 1)).prod)) :
      ((⟨(cast (congrArg Fin h_axis.symm) j).val, ((s.eraseIdx ↑d).take (k + 1)).prod, (s.eraseIdx ↑d)[k]'h_k_sel⟩ : Slice).indices ((s.eraseIdx ↑d).take (k + 1)).prod u).val =
        u.val * s[k] + j.val := by
      have h_stop : ((s.eraseIdx ↑d).take (k + 1)).prod = ((s.eraseIdx ↑d).take k).prod * s[k] := by
        rw [h_take_sel, h_axis]
      rw [indices_val_congr h_slice_k]
      exact indices_stop h_stop ⟨u.val, Nat.lt_of_lt_of_eq u.isLt (by rw [h_slice_k])⟩
    simp only [h_idx_k, h_idx_sel, Fin.val_cast, Fin.divNat, Fin.modNat]
    erw [h_idx_d]
    have h_dropL : ((s.eraseIdx k).drop d.val).prod = (s.drop (d.val + 1)).prod := by
      rw [DropEraseIdx.eq.Drop.of.Lt h_k]
    have h_dropR : ((s.eraseIdx ↑d).drop (k + 1)).prod =
        ((s.take d.val).drop (k + 1)).prod * (s.drop (d.val + 1)).prod := by
      rw [DropEraseIdx.eq.AppendDropTake.of.Ge (show (d : ℕ) ≥ k + 1 by omega), List.prod_append]
    have h_dropk : (s.drop (k + 1)).prod =
        ((s.take d.val).drop (k + 1)).prod * (s.drop d.val).prod := by
      have h_kd : k + 1 ≤ d.val := Nat.succ_le_of_lt h_k
      have : s.drop (k + 1) = (s.take d.val).drop (k + 1) ++ s.drop d.val := by
        rw [← List.take_append_drop (d.val - (k + 1)) (s.drop (k + 1))]
        congr 1
        ·
          rw [List.drop_take]
        ·
          rw [List.drop_drop, Nat.add_sub_of_le h_kd]
      rw [this, List.prod_append]
    have h_dropd : (s.drop d.val).prod = s[d] * (s.drop (d.val + 1)).prod := by
      rw [List.drop_eq_getElem_cons d.isLt, List.prod_cons]
      rfl
    simp only [h_d1, h_dropL, h_dropR, h_dropk, h_dropd, h_get_d]
    refine select_sum_index (n_suf := (s.drop (d.val + 1)).prod)
      (n_mid := ((s.take d.val).drop (k + 1)).prod)
      (n_d := s[d]) (n_k := s[k]) (q := q.val) (r := r.val) (j := j.val) (t := t.val)
      (i := i.val) i.isLt
      (Nat.lt_of_lt_of_eq r.isLt (by rw [h_d1, h_dropL]))
      (by simpa [h_d1, h_dropL] using h_qr)


-- created on 2025-11-28
-- updated on 2026-12-28
