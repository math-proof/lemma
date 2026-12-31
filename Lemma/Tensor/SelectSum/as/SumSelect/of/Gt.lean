import Lemma.Fin.Sum.All_Eq.Eq
import Lemma.List.DropEraseIdx.eq.AppendDropTake.of.Ge
import Lemma.List.DropEraseIdx.eq.Drop.of.Lt
import Lemma.List.EraseIdxEraseIdx.of.Gt.GtLength
import Lemma.List.MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength
import Lemma.List.ProdDropTake_Add_1.eq.MulProdDrop_Add_1Get.Gt.GtLength
import Lemma.List.ProdEraseIdx.eq.MulProdS.Lt
import Lemma.List.ProdEraseIdxTake_Add_1.eq.MulProdTake_Sub_1Get.Gt.GtLength
import Lemma.List.TakeEraseIdx.eq.Take.of.Ge
import Lemma.Nat.Mod_Mul.eq.AddMul_Mod.of.Lt
import Lemma.Nat.ValCast.eq.Val.of.Eq
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.DataSum.eq.Sum_DataSelect
import Lemma.Tensor.SEqSelectS.of.SEq
import Lemma.Tensor.SEqSum.of.LeLength
import Lemma.Vector.GetSum.eq.Sum_Get
open Nat List Bool Finset Tensor Vector Fin Set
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

private lemma select_sum_index
  {n_suf n_mid n_axis q r j t : ℕ}
-- given
  (d i : ℕ)
  (h_j : j < n_axis)
  (h_r : r < n_mid * n_suf)
  (h_t : t = q * (n_mid * n_suf) + r) :
-- imply
  (r + n_mid * n_suf * (q * d + i)) % n_suf + n_suf * ((r + n_mid * n_suf * (q * d + i)) / n_suf * n_axis + j) =
    (t % n_suf + n_suf * (t / n_suf * n_axis + j)) % (n_mid * (n_axis * n_suf)) + n_mid * (n_axis * n_suf) * ((t % n_suf + n_suf * (t / n_suf * n_axis + j)) / (n_mid * (n_axis * n_suf)) * d + i) := by
-- proof
  subst h_t
  if h_suf : n_suf = 0 then
    subst h_suf
    simp at h_r
  else
    have h_suf_pos : 0 < n_suf := Nat.pos_of_ne_zero h_suf
    have h_mid : 0 < n_mid := by
      cases n_mid with
      | zero => simp at h_r
      | succ _ => exact Nat.succ_pos _
    have h_axis : 0 < n_axis := Nat.lt_of_le_of_lt (Nat.zero_le j) h_j
    rw [show n_mid * n_suf * (q * d + i) = n_mid * (q * d + i) * n_suf by ring]
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ h_suf_pos]
    rw [show q * (n_mid * n_suf) = q * n_mid * n_suf by ring]
    rw [Nat.add_comm (q * n_mid * n_suf) r, Nat.add_mul_mod_self_right]
    rw [Nat.add_mul_div_right _ _ h_suf_pos]
    have h_div : r / n_suf < n_mid := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h_r)
    have h_rem : r % n_suf + n_suf * j + n_suf * n_axis * (r / n_suf) < n_mid * (n_axis * n_suf) := by
      have h_mod : r % n_suf < n_suf := Nat.mod_lt _ h_suf_pos
      have h_j' : j + 1 ≤ n_axis := Nat.succ_le_of_lt h_j
      have h_div' : r / n_suf + 1 ≤ n_mid := Nat.succ_le_of_lt h_div
      have h_sum : n_suf + n_suf * j ≤ n_suf * n_axis := by
        have : n_suf * (j + 1) ≤ n_suf * n_axis := Nat.mul_le_mul_left _ h_j'
        rwa [Nat.mul_add, Nat.mul_one, Nat.add_comm] at this
      calc
        _ < n_suf + n_suf * j + n_suf * n_axis * (r / n_suf) := Nat.add_lt_add_right (Nat.add_lt_add_right h_mod _) _
        _ ≤ n_suf * n_axis + n_suf * n_axis * (r / n_suf) := Nat.add_le_add_right h_sum _
        _ = n_suf * n_axis * (r / n_suf + 1) := by ring
        _ ≤ n_suf * n_axis * n_mid := Nat.mul_le_mul_left _ h_div'
        _ = n_mid * (n_axis * n_suf) := by ring
    have h_left :
      r % n_suf + n_suf * ((r / n_suf + n_mid * (q * d + i)) * n_axis + j) =
        r % n_suf + n_suf * j + n_suf * n_axis * (r / n_suf) + n_mid * n_axis * n_suf * i + n_mid * n_axis * n_suf * d * q := by
      ring
    rw [h_left]
    change
      r % n_suf + n_suf * j + n_suf * n_axis * (r / n_suf) + n_mid * n_axis * n_suf * i + n_mid * n_axis * n_suf * d * q =
        (r % n_suf + n_suf * ((r / n_suf + q * n_mid) * n_axis + j)) % (n_mid * (n_axis * n_suf)) + n_mid * (n_axis * n_suf) * ((r % n_suf + n_suf * ((r / n_suf + q * n_mid) * n_axis + j)) / (n_mid * (n_axis * n_suf)) * d + i)
    have h_inner :
      r % n_suf + n_suf * ((r / n_suf + q * n_mid) * n_axis + j) =
        q * (n_mid * (n_axis * n_suf)) + (r % n_suf + n_suf * j + n_suf * n_axis * (r / n_suf)) := by
      ring
    rw [h_inner]
    have h_pos : 0 < n_mid * (n_axis * n_suf) := Nat.mul_pos h_mid (Nat.mul_pos h_axis h_suf_pos)
    rw [Nat.mul_comm q, Nat.mul_add_mod, Nat.mod_eq_of_lt h_rem]
    rw [Nat.mul_add_div h_pos, Nat.div_eq_of_lt h_rem]
    ring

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

/--
attribute generated:
- [path](?lemma=Tensor.SelectSum.as.SumSelect.of.Gt)
- [comm](?lemma=Tensor.SumSelect.as.SelectSum.of.Gt)
- [cast](?lemma=Tensor.SelectSum.eq.Cast_SumSelect.of.Gt)
-/
@[path, comm, cast]
private lemma main
  [AddCommMonoid α]
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_d : k > d)
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (X.sum k).select ⟨d, by grind⟩ ⟨i, by grind⟩ ≃ (X.select d i).sum (k - 1) := by
-- proof
  if h_k : k ≥ s.length then
    have := SEqSum.of.LeLength (show (s.eraseIdx ↑d).length ≤ k - 1 by grind) (X.select d i)
    symm
    apply this.trans
    apply SEqSelectS.of.SEq
    apply SEq_Sum.of.LeLength h_k
  else
    have h_k := Lt.of.NotGe h_k
    have h_i : i < s[d] := i.isLt
    apply SEq.of.SEqDataS.Eq
    ·
      rwa [← EraseIdxEraseIdx.of.Gt.GtLength (by omega)]
    ·
      rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
      apply SEqCast.of.SEq.Eq
      ·
        simp
        rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength]
        grind
      ·
        rw [DataSum.eq.Sum_DataSelect (X.select d i) ⟨k - 1, by grind⟩]
        apply SEq.of.All_EqGetS.Eq.fin
        ·
          intro t
          have h_t := t.isLt
          simp
          let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
          let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
          have h_q := q.isLt
          simp at h_q
          have h_i_lt : ↑i < (s.eraseIdx k)[d.val]'(by grind) := by
            rw [GetEraseIdx.eq.Get.of.Gt.GtLength h_k h_d]
            grind
          rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength (by grind) h_i_lt] at h_q
          have h_r := r.isLt
          rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
          rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
          rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          rw [GetSum.eq.Sum_Get.fin]
          simp [GetEraseIdx.eq.Get.of.Gt.GtLength h_k h_d]
          simp [DropEraseIdx.eq.AppendDropTake.of.Ge h_d]
          rw [DataSum.eq.Sum_DataSelect X ⟨k, by grind⟩]
          rw [GetSum.eq.Sum_Get.fin]
          have h_cast := (GetEraseIdx.eq.Get.of.Lt.GtLength h_k h_d).symm
          apply @Fin.Sum.All_Eq.Eq (h_n := h_cast)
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
              have h_lt : t < (⟨↑↑(cast (congrArg Fin h_cast) j), ↑((s.eraseIdx ↑d).take (k - 1 + 1)).prod, (s.eraseIdx d)[k - 1]'(by grind)⟩ : Slice).length ((s.eraseIdx ↑d).take (k - 1 + 1)).prod * ((s.eraseIdx ↑d).drop (k - 1 + 1)).prod := by
                simp
                rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength]
                rwa [← EraseIdxEraseIdx.of.Gt.GtLength (by omega) (by omega)]
                grind
              let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
              have h_q' := q'.isLt
              have h_r' := r'.isLt
              simp at h_q'
              rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength (by grind) (by grind)] at h_q'
              let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
              simp [EqAddSub.of.Ge (show k ≥ 1 by omega)] at h_r' h_q'_div h_r'_mod
              rw [DropEraseIdx.eq.Drop.of.Le (show d ≤ k by omega)] at h_r'
              have h_lt : (↑q * s[d] + ↑i) * (((s.take k).drop (↑d + 1)).prod * (s.drop (k + 1)).prod) + ↑r < (⟨↑↑j, ↑(s.take (k + 1)).prod, ↑s[k]⟩ : Slice).length (s.take (k + 1)).prod * (s.drop (k + 1)).prod := by
                simp
                rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength _ h_j]
                rw [ProdEraseIdx.eq.MulProdS]
                rw [ProdTake.eq.Mul_ProdDropTake.of.Ge (show k ≥ d + 1 by omega)]
                rw [MulMul.eq.Mul_Mul]
                apply AddMul.lt.Mul.of.Lt.Lt
                ·
                  simp
                  apply AddMul.lt.Mul.of.Lt.Lt
                  ·
                    rwa [TakeEraseIdx.eq.Take.of.Ge (show k ≥ d by omega)] at h_q
                  ·
                    grind
                ·
                  simp [DropEraseIdx.eq.AppendDropTake.of.Ge h_d] at h_r
                  exact h_r
              let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
              have h_qₐ := qₐ.isLt
              simp at h_qₐ
              rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength (by grind) (by grind)] at h_qₐ
              let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
              rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
              rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := qₐ) (j := rₐ)]
              ·
                rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
                rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
                rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
                repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                rw [GetCast.eq.Get.of.Eq.fin]
                ·
                  simp [h_cast.symm]
                  simp [Nat.ValCast.eq.Val.of.Eq h_cast]
                  simp [EqAddSub.of.Ge (show k ≥ 1 by omega)]
                  simp [DropEraseIdx.eq.Drop.of.Le (show d ≤ k by omega)]
                  let h_lt : (↑q' * s[k] + ↑j) * (s.drop (k + 1)).prod + ↑r' < (⟨↑↑i, ↑(s.take (↑d + 1)).prod, s[d]⟩ : Slice).length (s.take (↑d + 1)).prod * (s.drop (↑d + 1)).prod := by
                    simp
                    rw [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength d.isLt i.isLt]
                    rw [ProdEraseIdx.eq.MulProdS.Lt (show ↑d < k + 1 by omega)]
                    apply AddMul.lt.Mul.of.Lt.Lt _ h_r'
                    rw [ProdEraseIdxTake_Add_1.eq.MulProdTake_Sub_1Get.Gt.GtLength h_k h_d]
                    apply AddMul.lt.Mul.of.Lt.Lt h_q' h_j
                  let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
                  have h_qₑ := qₑ.isLt
                  simp at h_qₑ
                  have := LengthSlice.eq.ProdTake.of.GtGet.GtLength d.isLt i.isLt
                  simp at this
                  simp [this] at h_qₑ
                  let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
                  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₑrₑ]
                  rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by grind)]
                  rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                  apply congrArg
                  simp [ProdDrop.eq.MulProdSDrop.Le (show k + 1 ≥ d + 1 by omega) s] at ⊢ h_qₑ_div h_rₑ_mod
                  rw [ProdDropTake_Add_1.eq.MulProdDrop_Add_1Get.Gt.GtLength h_k h_d] at ⊢ h_qₑ_div h_rₑ_mod
                  repeat rw [Div_Mul.eq.DivDiv.comm] at h_qₑ_div
                  rw [DivAddMul.eq.Add_Div.of.Ne_0 (by grind)] at h_qₑ_div
                  rw [AddAdd.eq.Add_Add] at h_qₑ_div
                  rw [DivAddMul.eq.Add_Div.of.Ne_0 (by grind)] at h_qₑ_div
                  repeat rw [Mod_Mul.eq.AddMul_Mod.of.Lt (by assumption)] at h_rₑ_mod
                  simp [h_rₑ_mod]
                  repeat rw [MulAdd.eq.AddMulS]
                  rw [AddAdd.comm]
                  repeat rw [Add_Add.eq.AddAdd]
                  conv_rhs => rw [AddAdd.comm]
                  simp
                  rw [Mul_Mul.eq.MulMul] at h_qₐ_div h_rₐ_mod
                  rw [DivAddMul.eq.Add_Div.of.Ne_0 (by grind)] at h_qₐ_div
                  simp at h_rₐ_mod
                  simp [h_rₐ_mod]
                  simp [DropEraseIdx.eq.AppendDropTake.of.Ge (show k ≥ d + 1 by omega)] at h_q_div h_r_mod
                  rw [DropEraseIdx.eq.Drop.of.Lt h_d] at h_q'_div h_r'_mod
                  simp [h_r_mod, h_r'_mod]
                  rw [AddMulS.eq.MulAdd]
                  rw [Mul_Mul.eq.MulMul]
                  simp [AddMulS.eq.MulAdd]
                  left
                  rw [Mul_Mul.eq.MulMul]
                  simp [AddMulS.eq.MulAdd]
                  left
                  simp [h_qₐ_div]
                  repeat rw [MulAdd.eq.AddMulS]
                  rw [AddAdd.comm]
                  conv_rhs => rw [AddAdd.comm]
                  simp [h_q_div, h_r_mod]
                  simp [h_qₑ_div]
                  simp [h_q'_div, h_r'_mod]
                  simp [Div.eq.Zero.of.Lt h_j]
                  simp [DivDiv.eq.Div_Mul.comm]
                  rw [DivMod_Mul.eq.ModDiv.comm]
                ·
                  simp [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength d.isLt i.isLt]
              ·
                exact h_qₐrₐ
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

@[path, comm, cast]
private lemma ndarray
  [AddCommMonoid α]
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_d : k > d)
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  (X.sum k).select ⟨d, by grind⟩ ⟨i, by grind⟩ ≃ (X.select d i).sum (k - 1) := by
-- proof
  if h_k : k ≥ s.length then
    have := SEqSum.of.LeLength.ndarray (show (s.eraseIdx ↑d).length ≤ k - 1 by grind) (X.select d i)
    symm
    apply this.trans
    apply SEqSelectS.of.SEq.ndarray
    apply SEq_Sum.of.LeLength.ndarray h_k
  else
    have h_k := Lt.of.NotGe h_k
    have h_i : i < s[d] := i.isLt
    apply SEq.of.SEqDataS.Eq.ndarray
    ·
      rwa [← EraseIdxEraseIdx.of.Gt.GtLength (by omega)]
    ·
      have h_get_d : (s.eraseIdx k)[d.val]'(by simp [List.length_eraseIdx, h_k]; omega) = s[d] :=
        GetEraseIdx.eq.Get.of.Gt.GtLength h_k h_d
      have h_lenL :=
        MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp
          (s := s.eraseIdx k) (d := d.val) (i := i.val)
          (by simp [List.length_eraseIdx, h_k]; omega)
          (by simp [h_get_d])
      apply SEq.of.All_EqGetS.Eq.fun
        (congrArg List.prod (by rwa [← EraseIdxEraseIdx.of.Gt.GtLength (by omega)]))
      intro t
      have h_t := t.isLt
      have h_k1 : k - 1 < (s.eraseIdx ↑d).length := by
        have : (s.eraseIdx ↑d).length = s.length - 1 := by
          simp [List.length_eraseIdx, d.isLt]
        omega
      rw [DataSum.eq.Sum_DataSelect.ndarray (X.select d i) ⟨k - 1, h_k1⟩]
      rw [GetSum.eq.Sum_Get.fun]
      conv_lhs =>
        unfold NDArray.select
        dsimp
        erw [GetCast.eq.Get.of.Eq.fun (h := h_lenL)]
        rw [DataSum.eq.Sum_DataSelect.ndarray X ⟨k, h_k⟩]
      have h_d_len : d.val < (s.eraseIdx k).length := by
        simp [List.length_eraseIdx, h_k]
        omega
      have h_tL : (Fin.cast h_lenL.symm t).val <
          (⟨i.val, ((s.eraseIdx k).take (d.val + 1)).prod, (s.eraseIdx k)[d.val]'h_d_len⟩ : Slice).length
            ((s.eraseIdx k).take (d.val + 1)).prod *
          ((s.eraseIdx k).drop (d.val + 1)).prod := by
        simp only [Fin.val_cast]
        exact Nat.lt_of_lt_of_eq h_t h_lenL.symm
      let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_tL
      change
        (Function.flatten
          (Function.getSliceFin (Function.splitAt (∑ x, (X.select ⟨k, h_k⟩ x).data) (d.val + 1))
            ⟨i.val, ((s.eraseIdx k).take (d.val + 1)).prod, (s.eraseIdx k)[d.val]'h_d_len⟩))[Fin.cast h_lenL.symm t] =
          ∑ x, ((X.select d i).select ⟨k - 1, h_k1⟩ x).data
            (Fin.cast (congrArg List.prod (by rw [← EraseIdxEraseIdx.of.Gt.GtLength (by omega) (by omega)])) t)
      have h_flat :=
        GetFlatten.eq.Get.of.Eq_AddMul.fun
          (t := (Fin.cast h_lenL.symm t).val) (i := q) (j := r) h_qr
          (Function.getSliceFin
            (Function.splitAt (∑ x, (X.select ⟨k, h_k⟩ x).data) (d.val + 1))
            ⟨i.val, ((s.eraseIdx k).take (d.val + 1)).prod, (s.eraseIdx k)[d.val]'h_d_len⟩)
      have h_flat' :
        Function.flatten
          (Function.getSliceFin
            (Function.splitAt (∑ x, (X.select ⟨k, h_k⟩ x).data) (d.val + 1))
            ⟨i.val, ((s.eraseIdx k).take (d.val + 1)).prod, (s.eraseIdx k)[d.val]'h_d_len⟩)
          (Fin.cast h_lenL.symm t) =
        Function.getSliceFin
          (Function.splitAt (∑ x, (X.select ⟨k, h_k⟩ x).data) (d.val + 1))
          ⟨i.val, ((s.eraseIdx k).take (d.val + 1)).prod, (s.eraseIdx k)[d.val]'h_d_len⟩
          q r := by
        have h_idx : Fin.cast h_lenL.symm t = ⟨t.val, by simpa [Fin.val_cast] using h_tL⟩ := Fin.ext (by simp)
        simpa [GetElem.fin, h_idx] using h_flat
      simp only [GetElem.fin]
      rw [h_flat']
      have h_i_lt : i.val < (s.eraseIdx k)[d.val]'h_d_len := by
        rwa [GetEraseIdx.eq.Get.of.Gt.GtLength h_k h_d]
      have h_slice :=
        GetGetSlice.eq.Get.of.GtGet.GtLength.fun
          (s := s.eraseIdx k) (d := d.val) (j := i.val) h_d_len h_i_lt
          (v := Function.splitAt (∑ x, (X.select ⟨k, h_k⟩ x).data) (d.val + 1))
          (i := q)
      simp only [GetElem.getElem] at h_slice
      erw [h_slice]
      unfold Function.splitAt
      rw [Finset.sum_apply]
      apply @Fin.Sum.All_Eq.Eq
        (h_n := (GetEraseIdx.eq.Get.of.Lt.GtLength h_k (show (d : ℕ) < k by omega)).symm)
      intro j
      have h_j : j.val < s[k] := j.isLt
      have h_len_kj :=
        MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := s) (d := k) (i := j.val) h_k h_j
      have h_len_di :=
        MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (s := s) (d := d.val) (i := i.val) d.isLt i.isLt
      have h_axis : (s.eraseIdx ↑d)[k - 1]'h_k1 = s[k] :=
        GetEraseIdx.eq.Get.of.Lt.GtLength h_k (show (d : ℕ) < k by omega)
      have h_j' : (cast (congrArg Fin h_axis.symm) j).val < (s.eraseIdx ↑d)[k - 1]'h_k1 := by
        have h_val : (cast (congrArg Fin h_axis.symm) j).val = j.val :=
          Nat.ValCast.eq.Val.of.Eq h_axis.symm j
        rwa [h_val, h_axis]
      have h_len_sel :=
        MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp
          (s := s.eraseIdx ↑d) (d := k - 1) (i := (cast (congrArg Fin h_axis.symm) j).val) h_k1 h_j'
      unfold NDArray.select
      dsimp
      erw [GetCast.eq.Get.of.Eq.fun (h := h_len_kj)]
      erw [GetCast.eq.Get.of.Eq.fun (h := h_len_sel)]
      unfold Function.flatten Function.getSliceFin Function.splitAt
      erw [GetCast.eq.Get.of.Eq.fun (h := h_len_di)]
      apply congrArg X.data
      ext
      simp only [finProdFinEquiv_symm_apply]
      have h_take_k : (s.take (k + 1)).prod = (s.take k).prod * s[k] :=
        List.prod_take_succ s k h_k
      have h_take_d : (s.take (d.val + 1)).prod = (s.take d.val).prod * s[d] :=
        List.prod_take_succ s d.val d.isLt
      have h_take_k1 : ((s.eraseIdx ↑d).take (k - 1 + 1)).prod =
          ((s.eraseIdx ↑d).take (k - 1)).prod * (s.eraseIdx ↑d)[k - 1]'h_k1 :=
        List.prod_take_succ (s.eraseIdx ↑d) (k - 1) h_k1
      have h_slice_k1 :
        (⟨(cast (congrArg Fin h_axis.symm) j).val, ((s.eraseIdx ↑d).take (k - 1 + 1)).prod, (s.eraseIdx ↑d)[k - 1]'h_k1⟩ : Slice) =
          ⟨j.val, ((s.eraseIdx ↑d).take (k - 1 + 1)).prod, s[k]⟩ := by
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
      have h_idx_k1 (u : Fin ((⟨(cast (congrArg Fin h_axis.symm) j).val, ((s.eraseIdx ↑d).take (k - 1 + 1)).prod, (s.eraseIdx ↑d)[k - 1]'h_k1⟩ : Slice).length ((s.eraseIdx ↑d).take (k - 1 + 1)).prod)) :
        ((⟨(cast (congrArg Fin h_axis.symm) j).val, ((s.eraseIdx ↑d).take (k - 1 + 1)).prod, (s.eraseIdx ↑d)[k - 1]'h_k1⟩ : Slice).indices ((s.eraseIdx ↑d).take (k - 1 + 1)).prod u).val =
          u.val * s[k] + j.val := by
        have h_stop : ((s.eraseIdx ↑d).take (k - 1 + 1)).prod = ((s.eraseIdx ↑d).take (k - 1)).prod * s[k] := by
          rw [h_take_k1, h_axis]
        rw [indices_val_congr h_slice_k1]
        exact indices_stop h_stop ⟨u.val, Nat.lt_of_lt_of_eq u.isLt (by rw [h_slice_k1])⟩
      simp only [h_idx_k, h_idx_k1, Fin.val_cast, Fin.divNat, Fin.modNat]
      erw [h_idx_d]
      have h_drop_k : ((s.eraseIdx ↑d).drop (k - 1 + 1)).prod = (s.drop (k + 1)).prod := by
        have : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt h_d))
        rw [this, DropEraseIdx.eq.Drop.of.Lt h_d]
      have h_dropL : ((s.eraseIdx k).drop (d.val + 1)).prod =
          ((s.take k).drop (d.val + 1)).prod * (s.drop (k + 1)).prod := by
        rw [DropEraseIdx.eq.AppendDropTake.of.Ge (show k ≥ d.val + 1 by omega), List.prod_append]
      have h_dropR : (s.drop (d.val + 1)).prod =
          ((s.take k).drop (d.val + 1)).prod * (s.drop k).prod := by
        have h_kd : d.val + 1 ≤ k := by omega
        have : s.drop (d.val + 1) = (s.take k).drop (d.val + 1) ++ s.drop k := by
          rw [← List.take_append_drop (k - (d.val + 1)) (s.drop (d.val + 1))]
          congr 1
          ·
            rw [List.drop_take]
          ·
            rw [List.drop_drop, Nat.add_sub_of_le h_kd]
        rw [this, List.prod_append]
      have h_dropk : (s.drop k).prod = s[k] * (s.drop (k + 1)).prod := by
        rw [List.drop_eq_getElem_cons h_k, List.prod_cons]
      have h_getd : (s.eraseIdx k)[d.val]'h_d_len = s[d] :=
        GetEraseIdx.eq.Get.of.Gt.GtLength h_k h_d
      simp only [h_drop_k, h_dropL, h_dropR, h_dropk, h_getd]
      refine select_sum_index (n_suf := (s.drop (k + 1)).prod)
        (n_mid := ((s.take k).drop (d.val + 1)).prod)
        (n_axis := s[k]) (q := q.val) (r := r.val) (j := j.val) (t := t.val)
        s[d] i.val j.isLt
        (Nat.lt_of_lt_of_eq r.isLt h_dropL)
        (by simpa [h_dropL] using h_qr)


-- created on 2025-11-28
-- updated on 2026-12-28
