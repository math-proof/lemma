import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.List.DropPermute.eq.ListGet.of.Add.eq.SubLength_1
import Lemma.List.EqPermutePermute.of.In_Ioo_Length
import Lemma.List.ProdDrop.eq.MulProdDrop_Add_1Get.GtLength
import Lemma.List.ProdRotate.eq.MulProdS
import Lemma.List.ProdRotate.eq.Prod
import Lemma.List.TailDrop.eq.Drop_Add_1
import Lemma.List.TakeDrop.eq.Drop.of.LeLength_Add
import Lemma.List.TakeDropPermute.eq.Drop.of.Add.eq.SubLength_1
import Lemma.List.TakePermute.eq.Take
import Lemma.Nat.Add_AddMul.lt.Mul_Mul.of.Lt.Lt.Lt
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.Nat.Div.eq.Zero.of.Lt
import Lemma.Nat.DivAddMul.eq.Add_Div.of.Gt_0
import Lemma.Nat.EqSub_Sub.of.Gt
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Nat.ToNatSub_Neg.eq.Add1
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open List Nat Vector Tensor Bool Fin Set
set_option maxHeartbeats 400000


@[path]
private lemma main
  [NeZero d]
  [NeZero i]
  {s : List ℕ}
-- given
  (h : i + d = s.length - 1)
  (X : Tensor α s) :
-- imply
  have := NeZero.pos d
  (X.permute ⟨i, by omega⟩ d).permute ⟨i + d, by simp; omega⟩ (-d) ≃ X := by
-- proof
  intro h_d
  have h_i_eq : i = s.length - (1 + d) := by omega
  rw [@Tensor.Permute.eq.Ite (i := ⟨i + d, by simp; omega⟩) (d := -d)]
  simp
  split_ifs
  repeat omega
  have h_permute := EqPermutePermute.of.In_Ioo_Length (s := s) (i := i) (j := i + d) ⟨by omega, by omega⟩
  simp at h_permute
  rw [EqSubAdd.left] at h_permute
  have h_i := NeZero.pos i
  have h_Lt1d : 1 + d < s.length := by omega
  have hmin : (d + 1) ⊓ s.length - 1 = d := by
    rw [Nat.min_eq_left (show d + 1 ≤ s.length by omega)]
    omega
  have hmin' : (1 + d) ⊓ s.length - 1 = d := by omega
  have h_toNat := ToNatSub_Neg.eq.Add1 d
  apply SEqCast.of.SEq.Eq
  ·
    rw [h_toNat]
    simp only [List.length_permute]
    rw [hmin']
    rw [Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 (s := (s.permute ⟨i, by grind⟩ d)) (i := ⟨i + d, by simp; grind⟩) (by simp; omega) d]
    simp [Add.comm (a := d), hmin]
  ·
    rw [h_toNat]
    unfold Tensor.permuteTail
    simp
    apply SEq.of.SEqDataS.Eq
    ·
      simp [hmin']
      have := Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 (s := (s.permute ⟨i, by grind⟩ d)) (i := ⟨i + d, by simp; grind⟩) (by simp; omega) d
      simp only [show d + 1 = 1 + d by omega, List.length_permute, hmin'] at this
      rwa [← this]
    ·
      apply SEq.of.All_EqGetS.Eq
      ·
        intro t
        have h_t := t.isLt
        simp only [ProdAppend.eq.MulProdS] at h_t
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        have h_q := q.isLt
        have h_r := r.isLt
        simp [GetElem.getElem]
        rw [GetCast.eq.Get.of.Eq.fin]
        ·
          rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
          unfold Tensor.rotate
          simp
          rw [GetCast.eq.Get.of.Eq.fin]
          ·
            simp at h_q
            rw [← h_i_eq, TakePermute.eq.Take ⟨i, by grind⟩] at h_q
            simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_r
            let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r
            have h_qₐ := qₐ.isLt
            have h_rₐ := rₐ.isLt
            have h_d_lt_1d : d < 1 + d := by omega
            simp [EqMin.of.Lt h_Lt1d, EqSub_Sub.of.Gt h_Lt1d, EqMod.of.Lt h_d_lt_1d] at h_qₐ h_rₐ
            rw [← h_i_eq] at h_qₐ h_rₐ
            simp [DropPermute.eq.ListGet.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h] at h_qₐ
            rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
            rw [GetTranspose.eq.Get.fin]
            rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
            rw [GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop.fin]
            rw [@Tensor.Permute.eq.Ite (i := ⟨i, by omega⟩) (d := d)]
            simp
            split_ifs
            ·
              omega
            ·
              simp
              have h_lt : q * ((s.permute ⟨i, by grind⟩ d).drop (s.length - (1 + d))).prod + (rₐ * ((s.permute ⟨i, by grind⟩ d).drop (s.length - (1 + d) + ((1 + d) ⊓ s.length - 1) % (s.length - (s.length - (1 + d))))).prod + qₐ) < (s.take i).prod * (((s.drop i).take (d + 1)).rotate 1 ++ (s.drop i).drop (d + 1)).prod := by
                simp [EqSub_Sub.of.Gt h_Lt1d]
                simp [← h_i_eq]
                simp [EqMin.of.Lt h_Lt1d, EqMod.of.Lt h_d_lt_1d]
                simp [DropPermute.eq.ListGet.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h]
                rw [Add_Add.eq.AddAdd (a := i)]
                rw [MulProdS.eq.ProdAppend]
                rw [AppendRotateTakeDrop.eq.DropPermute (i := ⟨i, by grind⟩)]
                have h_append := EqAppendTake__Drop ((s.permute ⟨i, by grind⟩ d).drop i) d
                rw [DropDrop.eq.Drop_Add] at h_append
                rw [DropPermute.eq.ListGet.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h] at h_append
                have h_append := congrArg List.prod h_append
                simp at h_append
                rw [← h_append]
                apply Add_AddMul.lt.Mul_Mul.of.Lt.Lt.Lt _ h_rₐ h_qₐ
                have h_q := q.isLt
                simp [← h_i_eq] at h_q
                rwa [TakePermute.eq.Take (i := ⟨i, by grind⟩)] at h_q
              rw [GetCast.eq.Get.of.Eq.fin]
              ·
                let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
                let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
                have h_r' := r'.isLt
                simp only [ProdAppend.eq.MulProdS] at h_r'
                rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
                unfold Tensor.permuteHead
                simp
                rw [GetCast.eq.Get.of.Eq.fin]
                ·
                  unfold Tensor.rotate
                  simp
                  have h_i_add_d1 : i + (d + 1) = s.length := by omega
                  simp [h_i_add_d1] at h_r'
                  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := ⟨r', by simp [h_r']⟩) (j := ⟨0, by grind⟩) (by simp [h_i_add_d1])]
                  rw [GetCast.eq.Get.of.Eq.fin]
                  ·
                    simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_r'
                    let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
                    let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
                    rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₑrₑ]
                    rw [GetTranspose.eq.Get.fin]
                    rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                    repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop.fin]
                    have h_Led1 : d + 1 ≤ s.length - i := by omega
                    simp [EqMin.of.Le h_Led1]
                    have h_Lt1'd1 : 1 < d + 1 := by omega
                    simp [EqMod.of.Lt h_Lt1'd1]
                    simp [h_i_add_d1]
                    apply congrArg
                    simp [h_qr]
                    simp [← h_i_eq]
                    simp [EqMin.of.Lt h_Lt1d]
                    rw [DropPermute.eq.RotateDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h]
                    simp [ProdRotate.eq.Prod]
                    simp [h_q'_div]
                    simp [EqSub_Sub.of.Gt h_Lt1d]
                    simp [EqMin.of.Lt h_Lt1d, ← h_i_eq]
                    simp [h_i_add_d1]
                    simp [EqMod.of.Lt h_d_lt_1d]
                    rw [DropPermute.eq.RotateDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h]
                    simp [ProdRotate.eq.Prod]
                    simp [DropPermute.eq.ListGet.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h]
                    rw [TailTake.eq.TakeTail, TailDrop.eq.Drop_Add_1]
                    rw [TakeDrop.eq.Drop.of.LeLength_Add (show i + 1 + d ≥ s.length by omega)]
                    have h_Gei_d1 : i + (d + 1) ≥ s.length := by omega
                    simp [TakeDrop.eq.Drop.of.LeLength_Add h_Gei_d1]
                    rw [DivAddMul.eq.Add_Div.of.Gt_0]
                    ·
                      rw [MulAdd.eq.AddMulS]
                      simp [AddAdd.eq.Add_Add]
                      simp [DropPermute.eq.RotateDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h] at h_rₐ
                      have h_lt := AddMul.lt.Mul.of.Lt.Lt h_rₐ h_qₐ
                      rw [TakeRotate.eq.Drop.of.EqLength_Add (by grind)] at h_lt
                      simp at h_lt
                      rw [MulProdDrop_Add_1.eq.ProdDrop.of.GtLength (by grind)] at h_lt
                      simp [Div.eq.Zero.of.Lt h_lt]
                      simp [EqMin.of.Le h_Led1] at h_qₑ_div h_rₑ_mod
                      simp [EqMod.of.Lt h_Lt1'd1] at h_qₑ_div h_rₑ_mod
                      simp only [TakeDrop.eq.Drop.of.LeLength_Add h_Gei_d1] at h_qₑ_div h_rₑ_mod
                      simp [TakeDrop.eq.ListGet.of.GtLength (show i < s.length by omega)] at h_qₑ_div h_rₑ_mod
                      simp [h_qₑ_div, h_rₑ_mod]
                      simp [EqMin.of.Lt h_Lt1d, EqSub_Sub.of.Gt h_Lt1d, EqMod.of.Lt h_d_lt_1d] at h_r'_mod
                      rw [← h_i_eq] at h_r'_mod
                      simp [DropPermute.eq.ListGet.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h] at h_r'_mod
                      simp [h_i_add_d1] at h_r'_mod
                      simp [TakeDrop.eq.Drop.of.LeLength_Add h_Gei_d1] at h_r'_mod
                      rw [DropPermute.eq.RotateDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h] at h_r'_mod
                      simp [ProdRotate.eq.Prod] at h_r'_mod
                      simp [h_r'_mod]
                      rw [TakeRotate.eq.Drop.of.EqLength_Add (by grind)] at h_rₐ
                      simp at h_rₐ
                      simp [EqMod.of.Lt h_lt, EqMod.of.Lt h_qₐ]
                      rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
                      simp [Div.eq.Zero.of.Lt h_qₐ]
                      simp [h_qₐrₐ]
                      left
                      simp [EqMin.of.Lt h_Lt1d, EqSub_Sub.of.Gt h_Lt1d, EqMod.of.Lt h_d_lt_1d]
                      rw [← h_i_eq]
                      rw [TakeDropPermute.eq.Drop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h]
                    ·
                      have h_r' := r'.isLt
                      simp [h_i_add_d1] at h_r'
                      rw [ProdRotate.eq.Prod] at h_r'
                      simp only [TakeDrop.eq.Drop.of.LeLength_Add h_Gei_d1] at h_r'
                      omega
                  ·
                    rw [MulProdS.eq.ProdRotate]
                ·
                  rw [MulProdS.eq.ProdAppend]
              ·
                rw [MulProdS.eq.ProdAppend]
                rw [Permute.eq.Append_AppendRotateTakeDrop]
          ·
            rw [MulProdS.eq.ProdRotate]
        ·
          rw [MulProdS.eq.ProdAppend]
      ·
        simp
        rw [MulProdS.eq.ProdAppend]
        have := Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 (s := (s.permute ⟨i, by grind⟩ d)) (i := ⟨i + d, by simp; grind⟩) (by simp; omega) d
        simp only [show d + 1 = 1 + d by omega, List.length_permute, hmin'] at this
        rw [hmin']
        simp [← this]
        rw [h_permute]

@[path]
private lemma ndarray
  [NeZero d]
  [NeZero i]
  {s : List ℕ}
-- given
  (h : i + d = s.length - 1)
  (X : NDArray α s) :
-- imply
  have := NeZero.pos d
  (X.permute ⟨i, by omega⟩ d).permute ⟨i + d, by simp; omega⟩ (-d) ≃ X := by
-- proof
  intro h_d
  have h_i_eq : i = s.length - (1 + d) := by omega
  have hcastEval {m p : ℕ} (h : m = p) (v : Fin m → α) (j : Fin p) := by
    simpa only [GetElem.fin] using GetCast.eq.Get.of.Eq.fun h v j
  have split_apply : ∀ {S : List ℕ} {dd : ℕ} (v : Fin S.prod → α)
    (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
      have h_lt : ii.val * (S.drop dd).prod + jj.val < S.prod := by
        rw [← List.prod_take_mul_prod_drop S dd]
        exact AddMul.lt.Mul ii jj
      Function.splitAt v dd ii jj =
        v ⟨ii.val * (S.drop dd).prod + jj.val, h_lt⟩ := by
    intro S dd v ii jj h_lt
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
  have flatten_at : ∀ {m n : ℕ} (v : Fin m → Fin n → α) (idx : Fin (m * n))
    (q : Fin m) (r : Fin n) (h : idx.val = q.val * n + r.val),
      Function.flatten v idx = v q r := by
    intro m n v idx q r h
    have h_k : idx = finProdFinEquiv (q, r) := by
      apply Fin.ext
      simp [h, Nat.mul_comm, Nat.add_comm]
    simp [h_k, Function.flatten, Equiv.symm_apply_apply]
  rw [Tensor.Permute.eq.Ite.ndarray (X.permute ⟨i, by omega⟩ d) ⟨i + d, by simp; omega⟩ (-d)]
  simp
  split_ifs
  repeat omega
  have h_permute := EqPermutePermute.of.In_Ioo_Length (s := s) (i := i) (j := i + d) ⟨by omega, by omega⟩
  simp at h_permute
  rw [EqSubAdd.left] at h_permute
  have h_i := NeZero.pos i
  have h_Lt1d : 1 + d < s.length := by omega
  have hmin : (d + 1) ⊓ s.length - 1 = d := by
    rw [Nat.min_eq_left (show d + 1 ≤ s.length by omega)]
    omega
  have hmin' : (1 + d) ⊓ s.length - 1 = d := by omega
  have h_toNat := ToNatSub_Neg.eq.Add1 d
  apply SEqCast.of.SEq.Eq
  ·
    rw [h_toNat]
    simp only [List.length_permute]
    rw [hmin']
    rw [Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 (s := (s.permute ⟨i, by grind⟩ d)) (i := ⟨i + d, by simp; grind⟩) (by simp; omega) d]
    simp [Add.comm (a := d), hmin]
  ·
    rw [h_toNat]
    unfold NDArray.permuteTail
    simp
    apply SEq.of.SEqDataS.Eq.ndarray
    ·
      simp [hmin']
      have := Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 (s := (s.permute ⟨i, by grind⟩ d)) (i := ⟨i + d, by simp; grind⟩) (by simp; omega) d
      simp only [show d + 1 = 1 + d by omega, List.length_permute, hmin'] at this
      rwa [← this]
    ·
      refine Vector.SEq.of.All_EqGetS.Eq.fun (h := ?_) (h_n := ?_)
      case refine_2 =>
        intro t
        have h_t := t.isLt
        simp only [ProdAppend.eq.MulProdS] at h_t
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        have h_q := q.isLt
        have h_r := r.isLt
        simp [GetElem.getElem]
        erw [hcastEval (by simp)]
        ·
          let Y := s.permute ⟨i, by omega⟩ d
          let K := Y.length - (1 + d)
          let R := (1 + d) ⊓ Y.length - 1
          let U := Y.drop K
          let k := R % U.length
          have hprodRow :
            (U.drop k).prod * (U.take k).prod = (U.rotate R).prod := by
            rw [Rotate.eq.AppendDrop__Take U R]
            simp [List.prod_append]
            rfl
          have hget := GetFlatten.eq.Get.of.Eq_AddMul.fun
            (v := fun i₁ j =>
              (NDArray.rotate
                (X := (⟨Function.splitAt (X.permute ⟨i, by omega⟩ d).data K i₁⟩ :
                  NDArray α U)) R).data j)
            h_qr
          simp only [GetElem.getElem, NDArray.rotate, _root_.cast_cast] at hget ⊢
          unfold Function.transpose at hget
          erw [hget]
          have hcast := GetCast.eq.Get.of.Eq.fun
            (v := Function.flatten
              (Function.transpose
                (Function.splitAt
                  (Function.splitAt (X.permute ⟨i, by omega⟩ d).data K q) k)))
            (i := r) hprodRow
          erw [hcast]
          ·
            simp at h_q
            rw [← h_i_eq, TakePermute.eq.Take ⟨i, by grind⟩] at h_q
            simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_r
            let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r
            have h_qₐ := qₐ.isLt
            have h_rₐ := rₐ.isLt
            have h_d_lt_1d : d < 1 + d := by omega
            simp [EqMin.of.Lt h_Lt1d, EqSub_Sub.of.Gt h_Lt1d, EqMod.of.Lt h_d_lt_1d] at h_qₐ h_rₐ
            rw [← h_i_eq] at h_qₐ h_rₐ
            simp [DropPermute.eq.ListGet.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h] at h_qₐ
            have hget2 := GetFlatten.eq.Get.of.Eq_AddMul.fun
              (v := Function.transpose
                (Function.splitAt
                  (Function.splitAt (X.permute ⟨i, by omega⟩ d).data K q) k))
              (t := (Fin.cast hprodRow.symm r).val) h_qₐrₐ
            simp only [GetElem.getElem] at hget2 ⊢
            erw [hget2]
            simp only [Function.transpose]
            repeat rw [split_apply]
            rw [Tensor.Permute.eq.Ite.ndarray X ⟨i, by omega⟩ d]
            simp
            split_ifs
            ·
              omega
            ·
              simp
              have h_lt : q * ((s.permute ⟨i, by grind⟩ d).drop (s.length - (1 + d))).prod + (rₐ * ((s.permute ⟨i, by grind⟩ d).drop (s.length - (1 + d) + ((1 + d) ⊓ s.length - 1) % (s.length - (s.length - (1 + d))))).prod + qₐ) < (s.take i).prod * (((s.drop i).take (d + 1)).rotate 1 ++ (s.drop i).drop (d + 1)).prod := by
                simp [EqSub_Sub.of.Gt h_Lt1d]
                simp [← h_i_eq]
                simp [EqMin.of.Lt h_Lt1d, EqMod.of.Lt h_d_lt_1d]
                simp [DropPermute.eq.ListGet.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h]
                rw [Add_Add.eq.AddAdd (a := i)]
                rw [MulProdS.eq.ProdAppend]
                rw [AppendRotateTakeDrop.eq.DropPermute (i := ⟨i, by grind⟩)]
                have h_append := EqAppendTake__Drop ((s.permute ⟨i, by grind⟩ d).drop i) d
                rw [DropDrop.eq.Drop_Add] at h_append
                rw [DropPermute.eq.ListGet.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h] at h_append
                have h_append := congrArg List.prod h_append
                simp at h_append
                rw [← h_append]
                apply Add_AddMul.lt.Mul_Mul.of.Lt.Lt.Lt _ h_rₐ h_qₐ
                have h_q := q.isLt
                simp [← h_i_eq] at h_q
                rwa [TakePermute.eq.Take (i := ⟨i, by grind⟩)] at h_q
              erw [hcastEval]
              ·
                let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
                let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
                have h_r' := r'.isLt
                simp only [ProdAppend.eq.MulProdS] at h_r'
                have hLenY : Y.length = s.length := by simp [Y, List.length_permute]
                have hK : K = s.length - (1 + d) := by
                  have : K = Y.length - (1 + d) := rfl
                  rw [this, hLenY]
                have hR : R = d := by
                  have : R = (1 + d) ⊓ Y.length - 1 := rfl
                  rw [this, hLenY, hmin']
                have hUlen : U.length = 1 + d := by
                  have : U = Y.drop K := rfl
                  rw [this, List.length_drop, hK, hLenY]
                  omega
                have hk : k = d := by
                  have : k = R % U.length := rfl
                  rw [this, hR, hUlen]
                  exact Nat.mod_eq_of_lt (by omega)
                have hKK : K + k = s.length - (1 + d) + ((1 + d) ⊓ s.length - 1) % (s.length - (s.length - (1 + d))) := by
                  rw [hK, hk, hmin']
                  have hden : s.length - (s.length - (1 + d)) = 1 + d := by omega
                  rw [hden, Nat.mod_eq_of_lt (by omega)]
                simp only [hKK] at ⊢
                simp only [hK] at ⊢
                simp only [Fin.cast_mk] at ⊢
                rw [flatten_at (m := (s.take i).prod)
                  (v := fun j =>
                    (NDArray.permuteHead (s := s.drop i)
                      (X := (⟨Function.splitAt X.data i j⟩ : NDArray α (s.drop i))) (d + 1)).data)
                  (q := q') (r := r') (h := h_q'r')]
                unfold NDArray.permuteHead
                simp
                erw [hcastEval (by simp)]
                ·
                  unfold NDArray.rotate
                  simp
                  have h_i_add_d1 : i + (d + 1) = s.length := by omega
                  simp [h_i_add_d1] at h_r'
                  have h_n1 : ((s.drop i).drop (d + 1)).prod = 1 := by
                    have hnil : (s.drop i).drop (d + 1) = [] := by
                      apply List.drop_eq_nil_of_le
                      rw [List.length_drop]
                      omega
                    rw [hnil]
                    simp
                  let q0 : Fin (((s.drop i).take (d + 1)).rotate 1).prod :=
                    ⟨(r' : ℕ), h_r'⟩
                  let r0 : Fin ((s.drop i).drop (d + 1)).prod :=
                    ⟨0, by rw [h_n1]; decide⟩
                  rw [flatten_at (q := q0) (r := r0)
                    (h := by
                      simp only [Fin.val_cast]
                      have hq0 : (q0 : ℕ) = (r' : ℕ) := rfl
                      have hr0 : (r0 : ℕ) = 0 := rfl
                      rw [hq0, hr0]
                      rw [h_n1]
                      simp)]
                  have hr0val : (r0 : ℕ) = 0 := rfl
                  have h_rot : (((s.drop i).take (d + 1)).drop (1 % ((s.drop i).take (d + 1)).length)).prod * (((s.drop i).take (d + 1)).take (1 % ((s.drop i).take (d + 1)).length)).prod = (((s.drop i).take (d + 1)).rotate 1).prod := by
                    rw [Rotate.eq.AppendDrop__Take]
                    simp [List.prod_append]
                  have hcast2 := GetCast.eq.Get.of.Eq.fun
                    (h := h_rot)
                    (v := Function.flatten
                      (Function.transpose
                        (Function.splitAt
                          (Function.splitAt (Function.splitAt X.data i q') (d + 1))
                          (1 % ((s.drop i).take (d + 1)).length))))
                    (i := q0)
                  erw [hcast2]
                  ·
                    simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_r'
                    let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
                    let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
                    have hgetE := GetFlatten.eq.Get.of.Eq_AddMul.fun
                      (v := Function.transpose
                        (Function.splitAt
                          (Function.splitAt
                            (Function.splitAt X.data i q') (d + 1))
                          (1 % ((s.drop i).take (d + 1)).length)))
                      (t := (Fin.cast h_rot.symm q0).val) h_qₑrₑ
                    simp only [GetElem.getElem] at hgetE ⊢
                    erw [hgetE]
                    simp only [Function.transpose]
                    have hsplitOuter := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
                      (s := (s.drop i).take (d + 1))
                      (d := 1 % ((s.drop i).take (d + 1)).length)
                      (v := Function.splitAt (Function.splitAt X.data i q') (d + 1))
                      rₑ qₑ
                    simp only [GetElem.getElem] at hsplitOuter
                    rw [hsplitOuter]
                    repeat rw [split_apply]
                    simp only [hr0val]
                    have h_Led1 : d + 1 ≤ s.length - i := by omega
                    simp [EqMin.of.Le h_Led1]
                    have h_Lt1'd1 : 1 < d + 1 := by omega
                    simp [EqMod.of.Lt h_Lt1'd1]
                    simp [h_i_add_d1]
                    apply congrArg
                    apply Fin.ext
                    rw [Fin.val_cast]
                    simp [h_qr]
                    simp [← h_i_eq]
                    simp [EqMin.of.Lt h_Lt1d]
                    rw [DropPermute.eq.RotateDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h]
                    simp [ProdRotate.eq.Prod]
                    simp [h_q'_div]
                    simp [EqSub_Sub.of.Gt h_Lt1d]
                    simp [EqMin.of.Lt h_Lt1d, ← h_i_eq]
                    simp [h_i_add_d1]
                    simp [EqMod.of.Lt h_d_lt_1d]
                    rw [DropPermute.eq.RotateDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h]
                    simp [ProdRotate.eq.Prod]
                    simp [DropPermute.eq.ListGet.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h]
                    rw [TailTake.eq.TakeTail, TailDrop.eq.Drop_Add_1]
                    rw [TakeDrop.eq.Drop.of.LeLength_Add (show i + 1 + d ≥ s.length by omega)]
                    have h_Gei_d1 : i + (d + 1) ≥ s.length := by omega
                    simp [TakeDrop.eq.Drop.of.LeLength_Add h_Gei_d1]
                    rw [DivAddMul.eq.Add_Div.of.Gt_0]
                    ·
                      rw [MulAdd.eq.AddMulS]
                      simp [AddAdd.eq.Add_Add]
                      simp [DropPermute.eq.RotateDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h] at h_rₐ
                      have h_lt := AddMul.lt.Mul.of.Lt.Lt h_rₐ h_qₐ
                      rw [TakeRotate.eq.Drop.of.EqLength_Add (by grind)] at h_lt
                      simp at h_lt
                      rw [MulProdDrop_Add_1.eq.ProdDrop.of.GtLength (by grind)] at h_lt
                      simp [Div.eq.Zero.of.Lt h_lt]
                      simp [EqMin.of.Le h_Led1] at h_qₑ_div h_rₑ_mod
                      simp [EqMod.of.Lt h_Lt1'd1] at h_qₑ_div h_rₑ_mod
                      simp only [TakeDrop.eq.Drop.of.LeLength_Add h_Gei_d1] at h_qₑ_div h_rₑ_mod
                      simp [TakeDrop.eq.ListGet.of.GtLength (show i < s.length by omega)] at h_qₑ_div h_rₑ_mod
                      simp [h_qₑ_div, h_rₑ_mod]
                      simp [EqMin.of.Lt h_Lt1d, EqSub_Sub.of.Gt h_Lt1d, EqMod.of.Lt h_d_lt_1d] at h_r'_mod
                      rw [← h_i_eq] at h_r'_mod
                      simp [DropPermute.eq.ListGet.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h] at h_r'_mod
                      simp [h_i_add_d1] at h_r'_mod
                      simp [TakeDrop.eq.Drop.of.LeLength_Add h_Gei_d1] at h_r'_mod
                      rw [DropPermute.eq.RotateDrop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h] at h_r'_mod
                      simp [ProdRotate.eq.Prod] at h_r'_mod
                      simp [h_r'_mod]
                      rw [TakeRotate.eq.Drop.of.EqLength_Add (by grind)] at h_rₐ
                      simp at h_rₐ
                      simp [EqMod.of.Lt h_lt, EqMod.of.Lt h_qₐ]
                      rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
                      simp [Div.eq.Zero.of.Lt h_qₐ]
                      simp [h_qₐrₐ]
                      left
                      simp [EqMin.of.Lt h_Lt1d, EqSub_Sub.of.Gt h_Lt1d, EqMod.of.Lt h_d_lt_1d]
                      rw [← h_i_eq]
                      rw [TakeDropPermute.eq.Drop.of.Add.eq.SubLength_1 (i := ⟨i, by grind⟩) h]
                    ·
                      have h_r' := r'.isLt
                      simp [h_i_add_d1] at h_r'
                      rw [ProdRotate.eq.Prod] at h_r'
                      simp only [TakeDrop.eq.Drop.of.LeLength_Add h_Gei_d1] at h_r'
                      omega
              ·
                rw [MulProdS.eq.ProdAppend]
                rw [Permute.eq.Append_AppendRotateTakeDrop]
      case refine_1 =>
        simp
        rw [MulProdS.eq.ProdAppend]
        have := Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 (s := (s.permute ⟨i, by grind⟩ d)) (i := ⟨i + d, by simp; grind⟩) (by simp; omega) d
        simp only [show d + 1 = 1 + d by omega, List.length_permute, hmin'] at this
        rw [hmin']
        simp [← this]
        rw [h_permute]


-- created on 2025-10-19
-- updated on 2026-12-18
