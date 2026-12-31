import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.GetPermute__Neg.eq.Get
import Lemma.List.MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength
import Lemma.List.Permute.eq.Rotate_SubLength_1.GtLength_0
import Lemma.List.Prod.eq.MulGet_SubLength_1ProdDropLast.GtLength_0
import Lemma.List.ProdDrop_SubLength_1.eq.Get_SubLength_1.GtLength_0
import Lemma.List.ProdDropTake_Add_1.eq.Get.GtLength
import Lemma.List.ProdPermute.eq.Prod
import Lemma.List.ProdRotate.eq.MulProdS.GtLength
import Lemma.List.TailPermute__Neg.eq.EraseIdx
import Lemma.Nat.Div.eq.Zero.of.Lt
import Lemma.Nat.DivAddMul.eq.Add_Div.of.Gt_0
import Lemma.Nat.DivDiv.eq.Div_Mul
import Lemma.Nat.EqMod_1'0
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Nat.LtDiv.of.Lt_Mul
import Lemma.Nat.ToNatSub_Neg.eq.Add_1
import Lemma.Tensor.DataCast.as.Data.of.Eq
import Lemma.Tensor.DataGet.as.GetSplitAtData.of.GtLength_0
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.LengthPermute__Neg.eq.Get
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetGetSlice.eq.Get.of.GtGet.GtLength
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Nat List Vector Bool Int Tensor Fin Set
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.Select.as.GetPermute)
- [cast](?lemma=Tensor.Select.eq.Cast_GetPermute)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  X.select d i ≃ (X.permute d (-d)).get ⟨i, by simp [LengthPermute__Neg.eq.Get]⟩ := by
-- proof
  apply SEq.of.SEqDataS.Eq
  ·
    apply EraseIdx.eq.TailPermute__Neg
  ·
    have h_s := Gt_0 d
    rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData]
    rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (i := ⟨i, by simp [GetPermute__Neg.eq.Get]⟩) (by simpa)]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength]
    ·
      simp
    ·
      simp
      apply SEq.of.All_EqGetS.Eq.fin
      ·
        intro t
        have h_t := t.isLt
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        simp at h_t
        rw [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength (by omega) (by omega)] at h_t
        have h_q := q.isLt
        simp at h_q
        rw [LengthSlice_Mul.eq.ProdTake.of.GtGet.GtLength (by omega) (by omega)] at h_q
        have h_r := r.isLt
        let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
        rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
        rw [GetGetSlice.eq.Get.of.GtGet.GtLength d.isLt i.isLt]
        have h_toNat := ToNatSub_Neg.eq.Add_1 d
        repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
        simp [TailPermute__Neg.eq.EraseIdx]
        simp [@Tensor.Permute.eq.Ite]
        split_ifs with h_d0 h_neg h_end
        ·
          simp [h_d0]
          rw [DataCast.eq.Cast_Data.of.Eq]
          ·
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              apply congrArg
              simp [h_d0] at h_q h_r
              simp [h_q] at ⊢ h_qr
              exact h_qr.symm
            ·
              rw [ProdPermute.eq.Prod]
          ·
            simp [h_d0]
            rw [EqPermute]
        ·
          omega
        ·
          have h_d_succ : d + 1 = s.length := by omega
          have h_s : s.take (s.length - (1 - (-d : ℤ)).toNat) ++ (s.drop (s.length - (1 - (-d : ℤ)).toNat)).rotate ((1 - (-d : ℤ)).toNat ⊓ s.length - 1) = s.permute d (-d) := by
            simp only [h_toNat]
            simp [h_d_succ]
            simp [h_end]
            rw [Rotate_SubLength_1.eq.Permute__Neg.of.GtLength_0]
            ·
              simp [← h_end]
            ·
              linarith [d.isLt]
          rw [DataCast.eq.Cast_Data.of.Eq h_s]
          unfold permuteTail
          repeat rw [GetCast.eq.Get.of.Eq.fin]
          ·
            simp
            simp [h_end] at h_t
            rw [DropLast.eq.Take_SubLength_1] at h_t
            have h_lt : ↑i * (s.eraseIdx ↑d).prod + ↑t < (s.take (s.length - (1 - (-d : ℤ)).toNat)).prod * ((s.drop (s.length - (1 - (-d : ℤ)).toNat)).rotate ((1 - (-d : ℤ)).toNat ⊓ s.length - 1)).prod := by
              simp only [h_toNat]
              simp [h_d_succ]
              simp [h_end]
              rw [ProdRotate.eq.MulProdS.GtLength (by omega)]
              rw [DropLast.eq.Take_SubLength_1]
              apply AddMul.lt.Mul.of.Lt.Lt _ h_t
              rw [ProdDrop_SubLength_1.eq.Get_SubLength_1.GtLength_0 (by omega)]
              grind
            let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
            have h_q' := q'.isLt
            have h_r' := r'.isLt
            let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
            rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
            unfold Tensor.rotate
            simp
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_r'
              let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
              let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
              rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
              rw [GetTranspose.eq.Get.fin]
              repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
              simp only [h_toNat] at *
              apply congrArg
              simp [h_d_succ] at *
              simp [EqMod_1'0] at h_r_mod
              simp [h_q_div, h_r_mod]
              simp [h_end] at ⊢ h_q'_div h_r'_mod
              rw [ProdDrop_SubLength_1.eq.Get_SubLength_1.GtLength_0 (by omega)]
              simp [h_rₐ_mod]
              simp [ProdRotate.eq.Prod] at h_q'_div h_r'_mod
              rw [Take_SubLength_1.eq.DropLast] at ⊢ h_t h_qₐ_div
              have h_lt : ↑i * s.dropLast.prod + ↑t < s.prod := by
                rw [Prod.eq.MulGet_SubLength_1ProdDropLast.GtLength_0 (s := s) (by omega)]
                apply AddMul.lt.Mul.of.Lt.Lt (by grind) h_t
              rw [EqMod.of.Lt h_lt] at h_r'_mod
              simp [h_q'_div, h_r'_mod]
              simp [h_r'_mod] at h_qₐ_div
              simp [EqMod.of.Lt h_t]
              simp [Div.eq.Zero.of.Lt h_lt]
              simp [h_qₐ_div]
              rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
              simp [Div.eq.Zero.of.Lt h_t]
            ·
              rw [MulProdS.eq.ProdAppend]
              rw [Rotate.eq.AppendDrop__Take]
          ·
            rw [MulProdS.eq.ProdAppend]
          ·
            rw [h_s]
        ·
          have h_d_succ : d + 1 ≤ s.length := by omega
          simp
          rw [GetCast.eq.Get.of.Eq.fin]
          ·
            simp
            have h_lt : ↑i * (s.eraseIdx ↑d).prod + ↑t < ((s.take (↑d + 1)).take ((s.take (↑d + 1)).length - (1 - (-d : ℤ)).toNat) ++ ((s.take (↑d + 1)).drop ((s.take (↑d + 1)).length - (1 - (-d : ℤ)).toNat)).rotate ((1 - (-d : ℤ)).toNat ⊓ (s.take (↑d + 1)).length - 1)).prod * (s.drop (↑d + 1)).prod := by
              simp only [h_toNat]
              simp [ProdRotate.eq.Prod]
              rw [mul_comm (a := (s.take ↑d).prod)]
              rw [MulMul.eq.Mul_Mul]
              rw [← ProdEraseIdx.eq.MulProdS]
              apply AddMul.lt.Mul.of.Lt.Lt i.isLt h_t
            let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
            have h_q' := q'.isLt
            have h_r' := r'.isLt
            let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
            rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
            unfold Tensor.permuteTail
            simp
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              simp only [ProdAppend.eq.MulProdS] at h_q'
              let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_q'
              have h_qₐ := qₐ.isLt
              simp only [h_toNat] at h_qₐ
              simp at h_qₐ
              have h_rₐ := rₐ.isLt
              let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
              rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
              simp [h_qₐ] at h_qₐrₐ
              simp
              unfold Tensor.rotate
              simp
              rw [GetCast.eq.Get.of.Eq.fin]
              ·
                simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_rₐ
                let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_rₐ
                let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
                rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₑrₑ]
                rw [GetTranspose.eq.Get.fin]
                repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                simp only [h_toNat] at ⊢ h_qₑ_div h_rₑ_mod
                simp at ⊢ h_qₑ_div h_rₑ_mod
                apply congrArg
                simp [h_qₐ]
                rw [ProdDropTake_Add_1.eq.Get.GtLength (by omega)]
                rw [TakeTake.eq.Take.of.Ge (by omega), ← h_qₐrₐ] at h_qₑ_div h_rₑ_mod
                rw [ProdEraseIdx.eq.MulProdS, Mul_Mul.eq.MulMul] at h_q'_div h_r'_mod
                rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_q'_div
                simp at h_r'_mod
                simp [← h_r_mod] at h_r'_mod
                simp [h_q'_div] at h_qₑ_div h_rₑ_mod
                rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₑ_div
                simp [h_qₑ_div, h_rₑ_mod, h_r'_mod]
                left
                rw [Add.comm (a := i.val), Add_Add.eq.AddAdd]
                simp
                rw [DivDiv.eq.Div_Mul]
                rw [mul_comm (b := (s.take ↑d).prod)]
                rw [ProdEraseIdx.eq.MulProdS] at h_t
                simp [Div.eq.Zero.of.Lt h_t]
                simp [h_q_div]
                rw [EqMod.of.Lt]
                ·
                  omega
                ·
                  apply LtDiv.of.Lt_Mul h_t
              ·
                rw [MulProdS.eq.ProdAppend]
                rw [Rotate.eq.AppendDrop__Take]
            ·
              rw [MulProdS.eq.ProdAppend]
          ·
            rw [MulProdS.eq.ProdAppend]
            simp only [h_toNat]
            simp [Permute__Neg.eq.Append_AppendRotateDropTake]
      ·
        simp [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength]
        rw [EraseIdx.eq.TailPermute__Neg]

@[path, cast]
private lemma ndarray
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  X.select d i ≃ (X.permute d (-d)).get ⟨i, by simp [LengthPermute__Neg.eq.Get.ndarray]⟩ := by
-- proof
  apply SEq.of.SEqDataS.Eq.ndarray
  ·
    apply EraseIdx.eq.TailPermute__Neg
  ·
    apply Vector.SEq.of.All_EqGetS.Eq.fun (h_n := congrArg List.prod (EraseIdx.eq.TailPermute__Neg d))
    intro t
    simp only [GetElem.fin]
    have split_lt : ∀ {S : List ℕ} {dd : ℕ} (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
      ii.val * (S.drop dd).prod + jj.val < S.prod := by
      intro S dd ii jj
      rw [← List.prod_take_mul_prod_drop S dd]
      exact AddMul.lt.Mul ii jj
    have split_apply : ∀ {S : List ℕ} {dd : ℕ} (v : Fin S.prod → α)
      (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
      Function.splitAt v dd ii jj = v ⟨ii.val * (S.drop dd).prod + jj.val, split_lt ii jj⟩ := by
      intro S dd v ii jj
      exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
    have flatten_at : ∀ {m n : ℕ} (v : Fin m → Fin n → α) (idx : Fin (m * n))
      (q : Fin m) (r : Fin n) (h : idx.val = q.val * n + r.val),
      Function.flatten v idx = v q r := by
      intro m n v idx q r h
      have h_k : idx = finProdFinEquiv (q, r) := by
        apply Fin.ext
        simp [h, Nat.mul_comm, Nat.add_comm]
      simp [h_k, Function.flatten, Equiv.symm_apply_apply]
    have ndCastData_apply : ∀ {S S' : List ℕ} (h : S = S') (Y : NDArray α S) (j : Fin S'.prod),
        (cast (congrArg (NDArray α) h) Y).data j =
          Y.data (Fin.cast (congrArg List.prod h).symm j) := by
      intro S S' h Y j
      subst h
      rfl
    have hcastEval {m p : ℕ} (h : m = p) (v : Fin m → α) (j : Fin p) := by
      simpa only [GetElem.fin] using GetCast.eq.Get.of.Eq.fun h v j
    have hcastEval2 {m p : ℕ} (h : m = p) (v : Fin m → (Fin (s.drop (d + 1)).prod → α)) (j : Fin p) := by
      simpa only [GetElem.fin] using GetCast.eq.Get.of.Eq.fun h v j
    have flatten_at2 : ∀ {m n : ℕ} (v : Fin m → Fin n → (Fin (s.drop (d + 1)).prod → α)) (idx : Fin (m * n))
      (q : Fin m) (r : Fin n) (h : idx.val = q.val * n + r.val),
      Function.flatten v idx = v q r := by
      intro m n v idx q r h
      have h_k : idx = finProdFinEquiv (q, r) := by
        apply Fin.ext
        simp [h, Nat.mul_comm, Nat.add_comm]
      simp [h_k, Function.flatten, Equiv.symm_apply_apply]
    have split_apply2 : ∀ {S : List ℕ} {dd : ℕ} (v : Fin S.prod → (Fin (s.drop (d + 1)).prod → α))
      (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
      Function.splitAt v dd ii jj = v ⟨ii.val * (S.drop dd).prod + jj.val, split_lt ii jj⟩ := by
      intro S dd v ii jj
      exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
    have hsel := Tensor.DataSelect.as.FlattenGetSliceSplitAtData.ndarray X i
    have hsel_eq := SEq.cast.comm (V := fun k => Fin k → α) hsel
    have hlen' : (s.permute d (-d)).length > 0 := by
      have hd := d.isLt
      simp [List.length_permute]
      omega
    let i' : Fin (s.permute d (-d))[0] := ⟨i, by simp [GetPermute__Neg.eq.Get]⟩
    have hget := Tensor.DataGet.as.GetSplitAtData.of.GtLength_0.ndarray hlen' (X.permute d (-d)) i'
    simp only [GetElem.getElem] at hget
    have hget_eq := SEq.cast.comm (V := fun k => Fin k → α) hget
    rw [hsel_eq, hget_eq]
    rw [GetCast.eq.Get.of.Eq.fun (h := hsel.left.symm)]
    rw [GetCast.eq.Get.of.Eq.fun (h := hget.left.symm)]
    let slice : Slice := ⟨i, (s.take (d + 1)).prod, s[d]⟩
    have hMN : slice.length (s.take (d + 1)).prod * (s.drop (d + 1)).prod = (s.eraseIdx d).prod :=
      MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp d.isLt i.isLt
    have htMN : t.val < slice.length (s.take (d + 1)).prod * (s.drop (d + 1)).prod :=
      hMN.symm ▸ t.isLt
    let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul htMN
    let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
    have h_q : q.val < (s.take d).prod :=
      LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp d.isLt i.isLt ▸ q.isLt
    have h_r : r.val < (s.drop (d + 1)).prod := r.isLt
    have h_flatten : Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1)) slice)
      (Fin.cast hsel.left t) =
      (Function.getSliceFin (Function.splitAt X.data (d + 1)) slice) q r := by
      apply flatten_at
      simp only [Fin.val_cast]
      exact h_qr
    have hq_lt : q.val * s[d] + i.val < (s.take (d + 1)).prod :=
      (AddMul.lt.Mul ⟨q.val, h_q⟩ i).trans_eq (ProdTake_Add_1.eq.MulProdTake.GtLength d.isLt).symm
    have h_getslice : (Function.getSliceFin (Function.splitAt X.data (d + 1)) slice) q =
        (Function.splitAt X.data (d + 1)) ⟨q.val * s[d] + i.val, hq_lt⟩ := by
      have h := GetGetSlice.eq.Get.of.GtGet.GtLength.fun (d := d) (s := s) (j := i.val) d.isLt i.isLt
        (Function.splitAt X.data (d + 1)) q
      simpa [slice] using h
    rw [h_flatten, h_getslice]
    repeat rw [split_apply]
    simp only [Fin.val_cast]
    have h_drop : (s.permute d (-d)).drop 1 = s.eraseIdx d := by
      rw [← Tail.eq.Drop_1, ← EraseIdx.eq.TailPermute__Neg d]
    simp only [h_drop]
    have h_toNat := ToNatSub_Neg.eq.Add_1 d
    simp only [Tensor.Permute.eq.Ite.ndarray]
    split_ifs with h_d0 h_neg h_pos h_end
    ·
      have h_dval : d.val = 0 := by omega
      have h_s : s = s.permute d (-d) := by
        simp [h_d0]
        rw [EqPermute]
      have hq0 : q.val = 0 := by
        have hq := h_q
        simp [h_dval] at hq
        omega
      have herase : s.eraseIdx d = s.tail := by
        rw [EraseIdx.eq.TailPermute__Neg d, ← h_s]
      have hN : (s.eraseIdx d).prod = (s.drop (d + 1)).prod := by
        rw [herase, Tail.eq.Drop_1]
        simp [h_dval]
      rw [ndCastData_apply (h := h_s)]
      apply congrArg X.data
      apply Fin.ext
      simp only [Fin.val_cast, i']
      have h_qr2 : t.val = r.val := by
        have h := h_qr
        rw [hq0] at h
        simpa using h
      simp [h_qr2, hN, hq0]
    ·
      have hd := d.isLt
      omega
    ·
      have hd := d.isLt
      omega
    ·
      have h_d_succ : d + 1 = s.length := by omega
      have h_s : s.take (s.length - (1 - (-d : ℤ)).toNat) ++ (s.drop (s.length - (1 - (-d : ℤ)).toNat)).rotate ((1 - (-d : ℤ)).toNat ⊓ s.length - 1) = s.permute d (-d) := by
        simp only [h_toNat]
        simp [h_d_succ]
        simp [h_end]
        rw [Rotate_SubLength_1.eq.Permute__Neg.of.GtLength_0]
        · simp [← h_end]
        · linarith [d.isLt]
      rw [ndCastData_apply (h := h_s)]
      unfold NDArray.permuteTail
      dsimp only
      erw [hcastEval]
      case h =>
        simp [List.prod_append]
      simp
      have h_t := t.isLt
      simp [h_end] at h_t
      rw [DropLast.eq.Take_SubLength_1] at h_t
      have h_lt : i.val * (s.eraseIdx d).prod + t.val < (s.take (s.length - (1 - (-d : ℤ)).toNat)).prod * ((s.drop (s.length - (1 - (-d : ℤ)).toNat)).rotate ((1 - (-d : ℤ)).toNat ⊓ s.length - 1)).prod := by
        simp only [h_toNat]
        simp [h_d_succ]
        simp [h_end]
        rw [ProdRotate.eq.MulProdS.GtLength (by omega)]
        rw [DropLast.eq.Take_SubLength_1]
        apply AddMul.lt.Mul.of.Lt.Lt _ h_t
        rw [ProdDrop_SubLength_1.eq.Get_SubLength_1.GtLength_0 (by omega)]
        grind
      let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
      have h_q' := q'.isLt
      have h_r' := r'.isLt
      let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
      rw [flatten_at (q := q') (r := r') (h := by
        simp only [i']
        simpa using h_q'r')]
      unfold Function.map NDArray.rotate
      dsimp only
      erw [hcastEval]
      case h =>
        rw [Rotate.eq.AppendDrop__Take]
      erw [hcastEval]
      case h =>
        rw [List.prod_append]
      simp only [Rotate.eq.AppendDrop__Take, List.prod_append] at h_r'
      let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
      let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
      rw [flatten_at (q := qₐ) (r := rₐ) (h := by
        simp only [Fin.val_cast]
        simpa using h_qₐrₐ)]
      simp only [Function.transpose]
      repeat rw [split_apply]
      simp only [h_toNat] at *
      apply congrArg X.data
      apply Fin.ext
      simp [h_d_succ] at *
      simp [EqMod_1'0] at h_r_mod
      simp [h_q_div, h_r_mod]
      simp [h_end] at ⊢ h_q'_div h_r'_mod
      rw [ProdDrop_SubLength_1.eq.Get_SubLength_1.GtLength_0 (by omega)]
      simp [h_rₐ_mod]
      simp [ProdRotate.eq.Prod] at h_q'_div h_r'_mod
      rw [Take_SubLength_1.eq.DropLast] at ⊢ h_t h_qₐ_div
      have h_lt2 : i.val * s.dropLast.prod + t.val < s.prod := by
        rw [Prod.eq.MulGet_SubLength_1ProdDropLast.GtLength_0 (s := s) (by omega)]
        apply AddMul.lt.Mul.of.Lt.Lt (by grind) h_t
      rw [EqMod.of.Lt h_lt2] at h_r'_mod
      simp [h_q'_div, h_r'_mod]
      simp [h_r'_mod] at h_qₐ_div
      simp [EqMod.of.Lt h_t]
      simp [Div.eq.Zero.of.Lt h_lt2]
      simp [h_qₐ_div]
      rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
      simp [Div.eq.Zero.of.Lt h_t]
    ·
      have h_d_succ : d + 1 ≤ s.length := by omega
      dsimp only
      erw [hcastEval]
      case h =>
        rw [MulProdS.eq.ProdAppend]
        simp only [h_toNat]
        simp [Permute__Neg.eq.Append_AppendRotateDropTake]
      simp
      have h_t := t.isLt
      have h_lt : i.val * (s.eraseIdx d).prod + t.val < ((s.take (d + 1)).take ((s.take (d + 1)).length - (1 - (-d : ℤ)).toNat) ++ ((s.take (d + 1)).drop ((s.take (d + 1)).length - (1 - (-d : ℤ)).toNat)).rotate ((1 - (-d : ℤ)).toNat ⊓ (s.take (d + 1)).length - 1)).prod * (s.drop (d + 1)).prod := by
        simp only [h_toNat]
        simp [ProdRotate.eq.Prod]
        rw [mul_comm (a := (s.take ↑d).prod)]
        rw [MulMul.eq.Mul_Mul]
        rw [← ProdEraseIdx.eq.MulProdS]
        apply AddMul.lt.Mul.of.Lt.Lt i.isLt h_t
      let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
      have h_q' := q'.isLt
      have h_r' := r'.isLt
      let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
      rw [flatten_at (q := q') (r := r') (h := by
        simp only [i']
        simpa using h_q'r')]
      have hpt : (({ data := Function.splitAt X.data (d.val + 1) } : NDArray (Fin (s.drop (d.val + 1)).prod → α) (s.take (d.val + 1))).permuteTail (1 - -(d : ℤ)).toNat).data q' =
        Function.flatten (fun j =>
          (NDArray.rotate (X := ⟨Function.splitAt (Function.splitAt X.data (d.val + 1)) ((s.take (d.val + 1)).length - (1 - -(d : ℤ)).toNat) j⟩)
            ((1 - -(d : ℤ)).toNat ⊓ (s.take (d.val + 1)).length - 1)).data)
          (Fin.cast (by simp) q') := by
        unfold NDArray.permuteTail
        dsimp only
        apply GetCast.eq.Get.of.Eq.fun (h := by simp)
      rw [hpt]
      simp only [List.prod_append] at h_q'
      let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_q'
      have h_qₐ := qₐ.isLt
      simp only [h_toNat] at h_qₐ
      simp at h_qₐ
      have h_rₐ := rₐ.isLt
      let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
      rw [flatten_at2 (q := qₐ) (r := rₐ) (h := by
        simp only [Fin.val_cast]
        simpa using h_qₐrₐ)]
      simp [h_qₐ] at h_qₐrₐ
      unfold NDArray.rotate
      dsimp only
      erw [hcastEval2]
      case h =>
        rw [Rotate.eq.AppendDrop__Take]
      erw [hcastEval2]
      case h =>
        rw [List.prod_append]
      simp only [Rotate.eq.AppendDrop__Take, List.prod_append] at h_rₐ
      let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_rₐ
      let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
      rw [flatten_at2 (q := qₑ) (r := rₑ) (h := by
        simp only [Fin.val_cast]
        simpa using h_qₑrₑ)]
      simp only [Function.transpose]
      repeat rw [split_apply2]
      rw [split_apply]
      apply congrArg X.data
      apply Fin.ext
      simp only [h_toNat] at ⊢ h_qₑ_div h_rₑ_mod
      simp at ⊢ h_qₑ_div h_rₑ_mod
      simp [h_qₐ]
      rw [ProdDropTake_Add_1.eq.Get.GtLength (by omega)]
      rw [TakeTake.eq.Take.of.Ge (by omega), ← h_qₐrₐ] at h_qₑ_div h_rₑ_mod
      simp only [ProdEraseIdx.eq.MulProdS, Mul_Mul.eq.MulMul] at h_q'_div h_r'_mod
      rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_q'_div
      simp at h_r'_mod
      simp [← h_r_mod] at h_r'_mod
      simp [h_q'_div] at h_qₑ_div h_rₑ_mod
      rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₑ_div
      simp [h_qₑ_div, h_rₑ_mod, h_r'_mod]
      left
      rw [Add.comm (a := i.val), Add_Add.eq.AddAdd]
      simp
      rw [DivDiv.eq.Div_Mul]
      rw [mul_comm (b := (s.take ↑d).prod)]
      simp only [ProdEraseIdx.eq.MulProdS] at h_t
      simp [Div.eq.Zero.of.Lt h_t]
      simp [h_q_div]
      rw [EqMod.of.Lt]
      ·
        omega
      ·
        apply LtDiv.of.Lt_Mul h_t


-- created on 2025-11-22
-- updated on 2026-12-27
