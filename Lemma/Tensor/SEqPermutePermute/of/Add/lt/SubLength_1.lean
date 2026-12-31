import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.List.DropPermute.eq.Drop
import Lemma.List.DropTakePermute.eq.ListGet.of.GtLength_Add
import Lemma.List.EqPermutePermute.of.In_Ioo_Length
import Lemma.List.ProdDrop.eq.MulProdS
import Lemma.List.ProdPermute.eq.Prod
import Lemma.List.ProdTakeDrop.eq.Get.GtLength
import Lemma.List.ProdTake_Add_1.eq.MulProdTakeDrop_Add_1_Get.GtLength
import Lemma.List.TakeDropTakePermute.eq.TakeDrop.of.GtLength_Add
import Lemma.List.TakePermute.eq.Take
import Lemma.Nat.AddMul.lt.Mul.of.Lt.Lt
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.Nat.Div.eq.Zero.of.Lt
import Lemma.Nat.DivAddMul.eq.Add_Div.of.Gt_0
import Lemma.Nat.DivDiv.eq.Div_Mul
import Lemma.Nat.EqSub_Sub.of.Gt
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Nat.ToNatSub_Neg.eq.Add
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Bool List Nat Tensor Vector Fin Set
set_option maxHeartbeats 400000


@[path]
private lemma main
  [NeZero d]
  [NeZero i]
  {s : List ℕ}
-- given
  (h : i + d < s.length - 1)
  (X : Tensor α s) :
-- imply
  have := NeZero.pos d
  have h_i : i < s.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right i d) h) (Nat.sub_le _ _)
  (X.permute ⟨i, h_i⟩ d).permute ⟨i + d, by simp; omega⟩ (-d) ≃ X := by
-- proof
  intro h_d h_i
  have h_i_pos := NeZero.pos i
  rw [@Tensor.Permute.eq.Ite (i := ⟨i + d, by simp; omega⟩) (d := -d)]
  simp
  have h_permute := EqPermutePermute.of.In_Ioo_Length (s := s) (i := i) (j := i + d) ⟨by omega, by omega⟩
  simp at h_permute
  rw [EqSubAdd.left] at h_permute
  have h_toNatSub := Cast.eq.OfNat (α := ℤ) 1 ▸ ToNatSub_Neg.eq.Add 1 d
  split_ifs with h_sub h_pos h_j_0 h_j_length
  repeat omega
  apply SEq.of.SEqDataS.Eq h_permute
  ·
    simp
    let s' := (s.permute ⟨i, by grind⟩ d).take (i + d + 1)
    have h_permute_simp : (s'.take (s'.length - (1 - -(d : ℤ)).toNat) ++ (s'.drop (s'.length - (1 - -(d : ℤ)).toNat)).rotate ((1 - -(d : ℤ)).toNat ⊓ s'.length - 1)).prod * ((s.permute ⟨i, by grind⟩ d).drop (i + d + 1)).prod = s.prod := by
      simp only [s', h_toNatSub]
      rw [MulProdS.eq.ProdAppend]
      apply congrArg
      simp
      repeat rw [EqMin.of.Lt (by omega)]
      simp only [Nat.add_comm 1]
      rw [AddAdd.eq.Add_Add]
      repeat rw [EqSubAdd]
      rw [Add_Add.eq.AddAdd]
      have := Permute__Neg.eq.Append_AppendRotateDropTake (s := (s.permute ⟨i, by grind⟩ d)) (i := ⟨i + d, by simp_all; grind⟩) (d := d)
      simp_all
    apply SEqCast.of.SEq.Eq
    ·
      rw [h_permute_simp, h_permute]
    ·
      apply SEq.of.All_EqGetS.Eq
      ·
        intro t
        have h_t := t.isLt
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        have h_q := q.isLt
        have h_r := r.isLt
        simp [GetFlatten.eq.Get.of.Eq_AddMul h_qr]
        unfold Tensor.permuteTail
        simp [GetElem.getElem]
        rw [GetCast.eq.Get.of.Eq.fin]
        ·
          simp only [ProdAppend.eq.MulProdS] at h_q
          let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_q
          let ⟨h_q'_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
          simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
          unfold Tensor.rotate
          simp
          have h_r' := r'.isLt
          rw [GetCast.eq.Get.of.Eq.fin]
          ·
            simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_r'
            let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
            rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
            rw [GetTranspose.eq.Get.fin]
            repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
            rw [@Tensor.Permute.eq.Ite (i := ⟨i, h_i⟩) (d := d)]
            simp
            split_ifs with h_i_eq_0
            omega
            simp
            have h_toNat := Cast.eq.OfNat (α := ℤ) 1 ▸ ToNatAdd.eq.Add 1 d
            rw [Nat.add_comm 1 d] at h_toNat
            have h_qₐ := qₐ.isLt
            have h_rₐ := rₐ.isLt
            simp [h_toNat] at h_qₐ h_rₐ
            have h_Leid : i + d + 1 ≤ s.length := by omega
            rw [EqMin.of.Le h_Leid] at h_qₐ h_rₐ
            rw [EqSub_Sub.of.Gt (by omega)] at h_qₐ h_rₐ
            simp [AddAdd.eq.Add_Add (c := 1)] at h_qₐ h_rₐ
            rw [Add_Add.eq.AddAdd (c := 1)] at h_qₐ
            have h_Ltid : i + d < s.length := by omega
            rw [DropTakePermute.eq.ListGet.of.GtLength_Add (i := ⟨i, h_i⟩) h_Ltid] at h_qₐ
            simp at h_qₐ
            rw [← TakeDrop.eq.DropTake] at h_rₐ
            rw [TakeTake.eq.Take.of.Ge (show d + 1 ≥ d by omega)] at h_rₐ
            rw [TakeDropPermute.eq.TakeDrop.of.GtLength_Add (i := ⟨i, h_i⟩) h_Ltid] at h_rₐ
            simp at h_rₐ
            simp [DropPermute.eq.Drop (i := ⟨i, h_i⟩)] at h_r
            have h_lt : (q' * (((s.permute ⟨i, h_i⟩ d).take (i + d + 1)).drop ((i + d + 1) ⊓ s.length - (1 + (d : ℤ)).toNat)).prod + (rₐ * (((s.permute ⟨i, h_i⟩ d).take (i + d + 1)).drop ((i + d + 1) ⊓ s.length - (1 + (d : ℤ)).toNat + ((1 + (d : ℤ)).toNat ⊓ ((i + d + 1) ⊓ s.length) - 1) % ((i + d + 1) ⊓ s.length - ((i + d + 1) ⊓ s.length - (1 + (d : ℤ)).toNat)))).prod + qₐ)) * ((s.permute ⟨i, h_i⟩ d).drop (i + d + 1)).prod + r < (s.take i).prod * (((s.drop i).take (d + 1)).rotate 1 ++ (s.drop i).drop (d + 1)).prod := by
              rw [MulProdS.eq.ProdAppend]
              rw [← Permute.eq.Append_AppendRotateTakeDrop (i := ⟨i, h_i⟩) (d := d)]
              rw [ProdPermute.eq.Prod]
              rw [EqMin.of.Lt (by omega)]
              rw [h_toNat]
              simp [AddAdd.eq.Add_Add]
              simp [Add_Add.eq.AddAdd (a := i)]
              simp [DropPermute.eq.Drop (i := ⟨i, h_i⟩)]
              rw [DropTakePermute.eq.RotateTakeDrop (i := ⟨i, h_i⟩)]
              rw [ProdRotate.eq.Prod]
              simp [DropTakePermute.eq.ListGet.of.GtLength_Add (i := ⟨i, h_i⟩) h_Ltid]
              rw [Prod.eq.MulProdS s (i + d + 1)]
              apply AddMul.lt.Mul.of.Lt.Lt
              ·
                rw [ProdTake.eq.Mul_ProdDropTake.of.Ge (show i + d + 1 ≥ i by omega)]
                simp [AddAdd.eq.Add_Add (c := 1), ← TakeDrop.eq.DropTake]
                apply AddMul.lt.Mul.of.Lt.Lt
                ·
                  have h_q' := q'.isLt
                  simp [h_toNat] at h_q'
                  rw [EqMin.of.Lt (by omega)] at h_q'
                  simp [AddAdd.eq.Add_Add (c := 1)] at h_q'
                  rw [TakeTake.eq.Take.of.Ge (show i + (d + 1) ≥ i by omega)] at h_q'
                  rwa [TakePermute.eq.Take (i := ⟨i, h_i⟩) (d := d)] at h_q'
                ·
                  rw [Prod.eq.MulProdS.comm ((s.drop i).take (d + 1)) 1]
                  rw [TakeTake.eq.Take.of.Ge (by omega)]
                  rw [TakeDrop.eq.ListGet.of.GtLength (by omega)]
                  rw [TakeDrop.eq.DropTake s]
                  simp
                  apply AddMul.lt.Mul.of.Lt.Lt
                  ·
                    have h_drop_take :
                      ((s.take (i + (d + 1))).drop (i + 1)).prod =
                        ((s.drop (i + 1)).take d).prod := by
                      have h_idx : i + (d + 1) = i + 1 + d := by omega
                      rw [h_idx]
                      exact congrArg List.prod
                        (TakeDrop.eq.DropTake s (i := i + 1) (j := d)).symm
                    rwa [h_drop_take]
                  ·
                    exact h_qₐ
              ·
                exact h_r
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              let ⟨qₜ, rₜ, h_qₜrₜ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
              let ⟨h_qₜ_div, h_rₜ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₜrₜ
              rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₜrₜ]
              unfold Tensor.permuteHead
              simp
              have h_rₜ := rₜ.isLt
              simp only [ProdAppend.eq.MulProdS] at h_rₜ
              rw [GetCast.eq.Get.of.Eq.fin]
              ·
                let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_rₜ
                let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
                rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₑrₑ]
                unfold Tensor.rotate
                simp
                have h_qₑ := qₑ.isLt
                simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_qₑ
                rw [GetCast.eq.Get.of.Eq.fin]
                ·
                  let ⟨qₓ, rₓ, h_qₓrₓ⟩ := Any_Eq_AddMul.Lt_Mul h_qₑ
                  let ⟨h_qₓ_div, h_rₓ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₓrₓ
                  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₓrₓ]
                  rw [GetTranspose.eq.Get.fin]
                  repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                  apply congrArg
                  simp [EqMin.of.Le (show d + 1 ≤ s.length - i by omega)]
                  rw [EqMod.of.Lt (show 1 < d + 1 by omega)]
                  simp [TakeDrop.eq.DropTake s]
                  simp [h_qr]
                  simp [DropPermute.eq.Drop (i := ⟨i, h_i⟩)]
                  simp [h_toNat] at h_qₜ_div
                  simp [EqMin.of.Le h_Leid] at h_qₜ_div
                  simp [AddAdd.eq.Add_Add (c := 1)] at h_qₜ_div
                  simp [Add_Add.eq.AddAdd (a := i)] at h_qₜ_div
                  simp [DropTakePermute.eq.RotateTakeDrop (i := ⟨i, h_i⟩)] at h_qₜ_div
                  rw [ProdRotate.eq.Prod] at h_qₜ_div
                  simp [DropTakePermute.eq.ListGet.of.GtLength_Add (i := ⟨i, h_i⟩) h_Ltid] at h_qₜ_div
                  simp [DropPermute.eq.Drop (i := ⟨i, h_i⟩)] at h_qₜ_div
                  rw [Div_Mul.eq.DivDiv.comm] at h_qₜ_div
                  rw [DivAddMul.eq.Add_Div.of.Gt_0] at h_qₜ_div
                  ·
                    simp [Div.eq.Zero.of.Lt h_r] at h_qₜ_div
                    rw [DivAddMul.eq.Add_Div.of.Gt_0] at h_qₜ_div
                    ·
                      have h_lt := AddMul.lt.Mul.of.Lt.Lt h_rₐ h_qₐ
                      rw [MulProdTakeDrop.eq.ProdTakeDrop.of.GtLength (by omega)] at h_lt
                      simp [Div.eq.Zero.of.Lt h_lt] at h_qₜ_div
                      simp [h_qₜ_div]
                      simp [h_toNat] at h_q'_div
                      simp [EqMin.of.Le h_Leid] at h_q'_div
                      simp [DropTakePermute.eq.RotateTakeDrop (i := ⟨i, h_i⟩)] at h_q'_div
                      simp [ProdRotate.eq.Prod] at h_q'_div
                      simp [Add.comm (a := d), Add_Add.eq.AddAdd]
                      simp [DropTake.eq.TakeDrop]
                      simp [h_rₑ_mod]
                      simp [h_toNat] at h_rₜ_mod
                      simp [EqMin.of.Le h_Leid] at h_rₜ_mod
                      simp [DropTakePermute.eq.RotateTakeDrop (i := ⟨i, h_i⟩)] at h_rₜ_mod
                      simp [AddAdd.eq.Add_Add (c := 1)] at h_rₜ_mod
                      simp [Add_Add.eq.AddAdd (a := i)] at h_rₜ_mod
                      simp [ProdRotate.eq.Prod] at h_rₜ_mod
                      simp [DropTakePermute.eq.ListGet.of.GtLength_Add (i := ⟨i, h_i⟩) h_Ltid] at h_rₜ_mod
                      simp [DropPermute.eq.Drop (i := ⟨i, h_i⟩)] at h_rₜ_mod
                      rw [MulAdd.eq.AddMulS] at h_rₜ_mod
                      simp [MulMul.eq.Mul_Mul, AddAdd.eq.Add_Add] at h_rₜ_mod
                      simp [h_rₜ_mod]
                      simp [Add_Add.eq.AddAdd, EqMod.of.Lt h_r]
                      simp [EqMin.of.Le (show d + 1 ≤ s.length - i by omega)] at h_qₓ_div h_rₓ_mod
                      rw [EqMod.of.Lt (show 1 < d + 1 by omega)] at h_qₓ_div h_rₓ_mod
                      simp [TakeTake.eq.Take.of.Ge (show d + 1 ≥ 1 by omega)] at h_qₓ_div h_rₓ_mod
                      simp [ProdTakeDrop.eq.Get.GtLength h_i] at h_qₓ_div h_rₓ_mod
                      simp [h_qₑ_div] at h_qₓ_div h_rₓ_mod
                      simp [Add_Add.eq.AddAdd] at h_qₓ_div h_rₓ_mod
                      simp [h_qₓ_div, h_rₓ_mod]
                      simp [Add_Add.eq.AddAdd] at h_rₜ_mod
                      have h_lt := AddMul.lt.Mul.of.Lt.Lt h_lt h_r
                      rw [EqMod.of.Lt h_lt] at h_rₜ_mod
                      simp [h_rₜ_mod]
                      rw [DivAddMul.eq.Add_Div.of.Gt_0 (by omega)]
                      simp [Div.eq.Zero.of.Lt h_r]
                      rw [DivAddMul.eq.Add_Div.of.Gt_0 (by omega)]
                      simp [EqMod.of.Lt h_qₐ, Div.eq.Zero.of.Lt h_qₐ]
                      simp [h_toNat] at h_qₐrₐ
                      simp [EqMin.of.Le h_Leid] at h_qₐrₐ
                      simp [show i + d + 1 - i = d + 1 by omega] at h_qₐrₐ
                      rw [TakeDropTakePermute.eq.TakeDrop.of.GtLength_Add (i := ⟨i, h_i⟩) (by simp; omega)] at h_qₐrₐ
                      simp [← h_qₐrₐ]
                      rw [ProdDrop.eq.MulProdS s i (d + 1)]
                      rw [Mul_Mul.eq.MulMul]
                      rw [Add_Add.eq.AddAdd]
                      simp [h_toNat] at h_q'r'
                      simp [EqMin.of.Le h_Leid] at h_q'r'
                      simp [DropTakePermute.eq.RotateTakeDrop (i := ⟨i, h_i⟩)] at h_q'r'
                      simp [ProdRotate.eq.Prod] at h_q'r'
                      rw [h_q'r']
                      have h_di : i + d + 1 = d + i + 1 := by omega
                      have h_drop : s.drop (i + d + 1) = s.drop (d + i + 1) := by
                        rw [h_di]
                      have h_prod :
                        (s.drop (i + d + 1)).prod = (s.drop (d + i + 1)).prod :=
                        congrArg List.prod h_drop
                      rw [h_prod]
                      rw [MulAdd.eq.AddMulS]
                    ·
                      have h_qₑ := qₑ.isLt
                      simp [ProdRotate.eq.Prod] at h_qₑ
                      grind
                  ·
                    grind
                ·
                  rw [MulProdS.eq.ProdAppend]
                  rw [Rotate.eq.AppendDrop__Take]
              ·
                rw [MulProdS.eq.ProdAppend]
            ·
              rw [MulProdS.eq.ProdAppend]
              rw [Permute.eq.Append_AppendRotateTakeDrop]
          ·
            simp [Rotate.eq.AppendDrop__Take]
        ·
          rw [MulProdS.eq.ProdAppend]
      ·
        grind

@[path]
private lemma ndarray
  [NeZero d]
  [NeZero i]
  {s : List ℕ}
-- given
  (h : i + d < s.length - 1)
  (X : NDArray α s) :
-- imply
  have := NeZero.pos d
  have h_i : i < s.length := by omega
  (X.permute ⟨i, h_i⟩ d).permute ⟨i + d, by simp; omega⟩ (-d) ≃ X := by
-- proof
  intro h_d h_i
  rw [Tensor.Permute.eq.Ite.ndarray (X.permute ⟨i, by omega⟩ d) ⟨i + d, by simp; omega⟩ (-d)]
  simp
  have h_permute := EqPermutePermute.of.In_Ioo_Length (s := s) (i := i) (j := i + d) ⟨by omega, by omega⟩
  simp at h_permute
  rw [EqSubAdd.left] at h_permute
  have h_toNatSub := Cast.eq.OfNat (α := ℤ) 1 ▸ ToNatSub_Neg.eq.Add 1 d
  split_ifs with h_sub h_pos h_j_0 h_j_length
  repeat omega
  apply SEq.of.SEqDataS.Eq.ndarray h_permute
  unfold NDArray.permuteTail Function.map
  simp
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
  have h_n :
    ((s.permute ⟨i, h_i⟩ (d : ℤ)).permute ⟨i + d, by simp; omega⟩ (-d)).prod =
        s.prod :=
    congrArg List.prod h_permute
  refine Vector.SEq.of.All_EqGetS.Eq.fun (h_n := h_n) ?_
  intro t
  let Y := s.permute ⟨i, by omega⟩ d
  let k := i + d + 1
  let P := (Y.take k).prod
  let Q := (Y.drop k).prod
  have hYlen : Y.length = s.length := by
    simp [Y, List.length_permute]
  have h_j : i + d < Y.length := by
    rw [hYlen]
    omega
  have hYprod : Y.prod = P * Q := by
    rw [← List.prod_append, List.take_append_drop]
  have hfinalprod :
    (Y.permute ⟨i + d, h_j⟩ (-d)).prod = P * Q := by
    rw [ProdPermute.eq.Prod, hYprod]
  have h_t' : t.val < P * Q := hfinalprod ▸ t.isLt
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t'
  have h_q := q.isLt
  have h_r := r.isLt
  set n : ℕ := ((1 : ℤ) - -(d : ℤ)).toNat with hn
  have hnat : n = 1 + d := h_toNatSub
  have hkmin : k ⊓ s.length = k := by omega
  have hK : k ⊓ s.length - n = i := by
    rw [hkmin, hnat]
    omega
  have hR : n ⊓ (k ⊓ s.length) - 1 = d := by
    rw [hkmin, hnat]
    omega
  have h_takei : (Y.take k).take i = Y.take i := by
    rw [List.take_take]
    simp [Nat.min_eq_left (by omega : i ≤ k)]
  have h_split :
    (Y.take i).prod * ((Y.take k).drop i).prod = (Y.take k).prod := by
    have h_split0 := congrArg List.prod (List.take_append_drop i (Y.take k))
    rw [h_takei] at h_split0
    simpa only [List.prod_append] using h_split0
  let L := (Y.take k).length - ((1 : ℤ) - -(d : ℤ)).toNat
  let R := ((1 : ℤ) - -(d : ℤ)).toNat ⊓ (Y.take k).length - 1
  let A := (Y.take k).take L
  let B := ((Y.take k).drop L).rotate R
  let M := (A ++ B).prod
  have h_len : (Y.take k).length = k := by
    simp [Y, List.length_take, hYlen, hkmin]
  have hK' : L = i := by
    dsimp only [L]
    rwa [h_len, ← hn, ← hkmin]
  have hR' : R = d := by
    dsimp only [R]
    rwa [h_len, ← hn, ← hkmin]
  have h_prefix_prod : M = P := by
    dsimp only [M, A, B]
    rw [List.prod_append, hK', hR', ProdRotate.eq.Prod, h_takei, h_split]
  have h_outer_prod : M * Q = (Y.permute ⟨i + d, h_j⟩ (-d)).prod :=
    h_prefix_prod ▸ hfinalprod.symm
  simp [GetElem.getElem]
  erw [hcastEval]
  case h =>
    exact h_outer_prod
  let q' : Fin M := Fin.cast h_prefix_prod.symm q
  let idx : Fin (M * Q) := Fin.cast h_outer_prod.symm t
  have h_idx : idx.val = q'.val * Q + r.val := by
    have ht : idx.val = t.val := rfl
    have hq : q'.val = q.val := rfl
    rwa [ht, hq]
  erw [flatten_at _ idx q' r h_idx]
  have h_inner_prod : A.prod * B.prod = M := by
    simp [M, A, B, List.prod_append]
  have hcastFunQ {m p : ℕ} (h : m = p) (v : Fin m → (Fin Q → α)) :
    cast (congrArg (fun n => Fin n → (Fin Q → α)) h) v =
        v ∘ Fin.cast h.symm := by
    funext j
    simp only [Function.comp_apply]
    simpa only [GetElem.fin] using GetCast.eq.Get.of.Eq.fun h v j
  erw [hcastFunQ]
  case h =>
    exact h_inner_prod
  simp only [Function.comp_apply]
  have flatten_atQ {m n : ℕ}
    (v : Fin m → Fin n → (Fin Q → α)) (idx : Fin (m * n))
      (q : Fin m) (r : Fin n) (h : idx.val = q.val * n + r.val) :
      Function.flatten v idx = v q r := by
    have h_k : idx = finProdFinEquiv (q, r) := by
      apply Fin.ext
      simp [finProdFinEquiv, h, Nat.mul_comm, Nat.add_comm]
    rw [h_k]
    simp [Function.flatten, Equiv.symm_apply_apply]
  have uniq_mul_add :
    ∀ {n a b r₁ r₂ : ℕ}, r₁ < n → r₂ < n →
        a * n + r₁ = b * n + r₂ → a = b ∧ r₁ = r₂ := by
    intro n a b r₁ r₂ h₁ h₂ h
    have hm₁ : (a * n + r₁) % n = r₁ := by
      simp [Nat.mod_eq_of_lt h₁]
    have hm₂ : (b * n + r₂) % n = r₂ := by
      simp [Nat.mod_eq_of_lt h₂]
    have hr : r₁ = r₂ := by rw [← hm₁, h, hm₂]
    subst hr
    exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h), rfl⟩
  have transport_first :
    ∀ {Q T V W r rX qK qX qE rE : ℕ},
        Q = T → V = W * T → rX = qE * T + rE →
        qK * Q + r = qX * V + rX →
        qK * T + r = (qX * W + qE) * T + rE := by
    intro Q T V W r rX qK qX qE rE hQ hV hrX h
    subst Q
    subst V
    rw [hrX] at h
    simpa only [Nat.mul_assoc, Nat.add_mul, Nat.add_assoc] using h
  have transport_second :
    ∀ {C W qa j qK qX qE : ℕ},
        C = W → qK = qa * C + j → qK = qX * W + qE →
        qa * W + j = qX * W + qE := by
    intro C W qa j qK qX qE hC hqK huniq
    subst C
    exact hqK.symm.trans huniq
  have transport_third :
    ∀ {D E j qd qe qE qe1 re1 : ℕ},
        D = E → j = qd * D + qe → j = qE →
        qE = qe1 * E + re1 →
        qd * E + qe = qe1 * E + re1 := by
    intro D E j qd qe qE qe1 re1 hD hj hjqE hqE
    subst D
    exact hj.symm.trans (hjqE.trans hqE)
  have final_arith :
    ∀ {t q Q r qa B qb qe E qd E1 D1 T qX re1 qe1 rE U : ℕ},
        t = q * Q + r →
        q = qa * B + qb →
        qb = qe * E + qd →
        B = E1 * D1 →
        E = D1 →
        Q = T →
        qa = qX →
        qe = re1 →
        qd = qe1 →
        r = rE →
        U = E1 * D1 * T →
        qX * U + ((re1 * D1 + qe1) * T + rE) = t := by
    intro t q Q r qa B qb qe E qd E1 D1 T qX re1 qe1 rE U
      ht hq hqb hB hE hQ hqa hqe hqd hr hU
    subst t
    subst q
    subst qb
    subst B
    subst E
    subst Q
    subst qa
    subst qe
    subst qd
    subst r
    subst U
    ring
  let q0 : Fin (A.prod * B.prod) := Fin.cast h_inner_prod.symm q'
  let ⟨qa, qb, h_qab⟩ := Any_Eq_AddMul.Lt_Mul q0.isLt
  erw [flatten_atQ _ q0 qa qb h_qab]
  simp only [NDArray.rotate]
  erw [hcastFunQ]
  case h =>
    simp [Rotate.eq.AppendDrop__Take, List.prod_append]
  simp only [Function.comp_apply]
  erw [hcastFunQ]
  case h =>
    simp [List.prod_append]
  simp only [Function.comp_apply]
  have hNraw : ((1 : ℤ) - -(d : ℤ)).toNat = 1 + d := by
    simpa [n] using h_toNatSub
  have hLraw :
    (Y.take k).length - ((1 : ℤ) - -(d : ℤ)).toNat = i := by
    rw [h_len, hNraw]
    omega
  have hRraw :
    ((1 : ℤ) - -(d : ℤ)).toNat ⊓ (Y.take k).length - 1 = d := by
    rw [h_len, hNraw]
    omega
  have hC0len :
    ((Y.take k).drop
        ((Y.take k).length - ((1 : ℤ) - -(d : ℤ)).toNat)).length = d + 1 := by
    rw [List.length_drop, hLraw]
    omega
  have hkmodraw :
    (((1 : ℤ) - -(d : ℤ)).toNat ⊓ (Y.take k).length - 1) %
      ((Y.take k).drop
        ((Y.take k).length - ((1 : ℤ) - -(d : ℤ)).toNat)).length = d := by
    rw [hRraw, hC0len]
    exact Nat.mod_eq_of_lt (by omega)
  let C0 := (Y.take k).drop L
  let k0 := R % C0.length
  let D := C0.drop k0
  let E := C0.take k0
  have hDEprod : B.prod = D.prod * E.prod := by
    dsimp only [B, C0, k0, D, E]
    rw [Rotate.eq.AppendDrop__Take, List.prod_append]
  have h_qb_lt : qb.val < D.prod * E.prod := hDEprod ▸ qb.isLt
  let ⟨qe, qd, h_qed⟩ := Any_Eq_AddMul.Lt_Mul h_qb_lt
  let idx2 : Fin (D.prod * E.prod) := Fin.cast hDEprod qb
  have h_idx2 : idx2.val = qb.val := rfl
  erw [flatten_atQ _ idx2 qe qd (by rwa [h_idx2])]
  have split_applyβ :
    ∀ {β : Type _} {S : List ℕ} {dd : ℕ} (v : Fin S.prod → β)
      (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
      Function.splitAt v dd ii jj =
        v ⟨ii.val * (S.drop dd).prod + jj.val, by rw [← List.prod_take_mul_prod_drop S dd]; exact AddMul.lt.Mul ii jj⟩ := by
    intro β S dd v ii jj
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
  simp only [Function.transpose]
  let zfun :=
    Function.splitAt
      (Function.splitAt (X.permute ⟨i, h_i⟩ ↑d).data k) L qa
  erw [split_applyβ (v := zfun) qd qe]
  have hC0split : E.prod * D.prod = C0.prod := by
    rw [← List.prod_append, List.take_append_drop]
  let jC0 : Fin C0.prod :=
    ⟨qd.val * D.prod + qe.val, hC0split ▸ AddMul.lt.Mul qd qe⟩
  dsimp only [zfun]
  erw [split_applyβ
    (v := Function.splitAt (X.permute ⟨i, h_i⟩ ↑d).data k)
    (ii := qa) (jj := jC0)]
  erw [split_apply]
  rw [Tensor.Permute.eq.Ite.ndarray X ⟨i, h_i⟩ (d : ℤ)]
  rw [dite_eq_right (show (d : ℤ) ≠ 0 by omega)]
  rw [dite_eq_left (show (0 : ℤ) < (d : ℤ) by omega)]
  have hii : (⟨i, h_i⟩ : Fin s.length).val ≠ 0 := by
    simpa using NeZero.ne i
  rw [dite_eq_right hii]
  let U := s.drop i
  let V := (U.take (d + 1)).rotate 1 ++ U.drop (d + 1)
  have hYappend : Y = s.take i ++ V :=
    Permute.eq.Append_AppendRotateTakeDrop ⟨i, h_i⟩ d
  have h_first_prod : Y.prod = (s.take i).prod * V.prod := by
    simpa [Y, U, V] using ProdPermute.eq.MulProd_ProdAppend ⟨i, h_i⟩ d
  have data_mk : ∀ (sh : List ℕ) (f : Fin sh.prod → α),
      ({ data := f } : NDArray α sh).data = f := fun _ _ => rfl
  erw [data_mk]
  erw [hcastEval]
  case h =>
    exact h_first_prod.symm
  have h_AC0 : A.prod * C0.prod = P := by
    dsimp only [A, C0]
    exact List.prod_take_mul_prod_drop (Y.take k) L
  let qK : Fin P :=
    ⟨qa.val * C0.prod + jC0.val, h_AC0 ▸ AddMul.lt.Mul qa jC0⟩
  let idxY : Fin Y.prod :=
    ⟨qK.val * Q + r.val, hYprod ▸ AddMul.lt.Mul qK r⟩
  let z : Fin ((s.take i).prod * V.prod) := idxY.cast h_first_prod
  have h_zval : z.val = qK.val * Q + r.val := rfl
  let ⟨qX, rX, h_qrX⟩ := Any_Eq_AddMul.Lt_Mul z.isLt
  erw [flatten_at _ z qX rX h_qrX]
  unfold NDArray.permuteHead
  simp only
  let W := (U.take (d + 1)).rotate 1
  let T := U.drop (d + 1)
  have hVT : W.prod * T.prod = V.prod := by
    simp [V, W, T, List.prod_append]
  have hUlen : U.length = s.length - i := by
    simp [U]
  have hWlen : W.length = d + 1 := by
    dsimp only [W]
    rw [List.length_rotate, List.length_take, hUlen]
    exact Nat.min_eq_left (by omega)
  have hYappend2 : Y = s.take i ++ W ++ T := by
    rw [hYappend]
    simp [V, W, T, List.append_assoc]
  have hPreLen : (s.take i ++ W).length = k := by
    simp [hWlen, k]
    omega
  have hYtakek : Y.take k = s.take i ++ W := by
    rw [hYappend2, ← hPreLen, List.take_left]
  have hYdropk : Y.drop k = T := by
    rw [hYappend2, ← hPreLen, List.drop_left]
  have hTakeILen : (s.take i).length = i := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt h_i)]
  have hDropPrefix : (s.take i ++ W).drop i = W := by
    have h := List.drop_left (l₁ := s.take i) (l₂ := W)
    rwa [hTakeILen] at h
  have hC0W : C0 = W := by
    dsimp only [C0]
    rwa [hYtakek, hK']
  have hQ_T : Q = T.prod := by
    exact congrArg List.prod hYdropk
  have hC0prod : C0.prod = W.prod := by
    rw [hC0W]
  erw [hcastEval]
  case h =>
    exact hVT
  let r2 : Fin (W.prod * T.prod) := Fin.cast hVT.symm rX
  let ⟨qE, rE, h_qErE⟩ := Any_Eq_AddMul.Lt_Mul r2.isLt
  erw [flatten_at _ r2 qE rE h_qErE]
  simp only [NDArray.rotate]
  let S1 := U.take (d + 1)
  let k1 := 1 % S1.length
  let D1 := S1.drop k1
  let E1 := S1.take k1
  have hS1len : S1.length = d + 1 := by
    dsimp only [S1]
    rw [List.length_take, hUlen]
    exact Nat.min_eq_left (by omega)
  have hdpos : 0 < d := NeZero.pos d
  have hOneLt : 1 < d + 1 := Nat.succ_lt_succ hdpos
  have hk1 : k1 = 1 := by
    dsimp only [k1]
    rw [hS1len]
    exact Nat.mod_eq_of_lt hOneLt
  have hRotProd : D1.prod * E1.prod = W.prod := by
    dsimp only [D1, E1, W, k1]
    rw [Rotate.eq.AppendDrop__Take, List.prod_append]
  have hcastFunT {m p : ℕ} (h : m = p) (v : Fin m → (Fin T.prod → α)) :
    cast (congrArg (fun n => Fin n → (Fin T.prod → α)) h) v =
        v ∘ Fin.cast h.symm := by
    funext j
    simpa only [Function.comp_apply, GetElem.fin] using
      GetCast.eq.Get.of.Eq.fun h v j
  have flatten_atT :
    ∀ {m n : ℕ} (v : Fin m → Fin n → (Fin T.prod → α))
      (idx : Fin (m * n)) (q : Fin m) (r : Fin n),
      idx.val = q.val * n + r.val → Function.flatten v idx = v q r := by
    intro m n v idx q r h
    have h_k : idx = finProdFinEquiv (q, r) := by
      apply Fin.ext
      simp [h, Nat.mul_comm, Nat.add_comm]
    rw [h_k]
    simp [Function.flatten, Equiv.symm_apply_apply]
  simp only [_root_.cast_cast]
  erw [hcastFunT]
  case h =>
    exact hRotProd
  simp only [Function.comp_apply]
  let q0 : Fin (D1.prod * E1.prod) := Fin.cast hRotProd.symm qE
  let ⟨qe1, re1, h_qe1re1⟩ := Any_Eq_AddMul.Lt_Mul q0.isLt
  erw [flatten_atT _ q0 qe1 re1 h_qe1re1]
  simp only [Function.transpose]
  erw [split_applyβ
    (v := Function.splitAt (Function.splitAt X.data i qX) (d + 1))
    (ii := re1) (jj := qe1)]
  repeat erw [split_apply]
  have hk0 : k0 = d := hkmodraw
  have hD1len : D1.length = d := by
    dsimp only [D1]
    rw [List.length_drop, hS1len, hk1]
    exact Nat.add_sub_cancel d 1
  have hW_DE : W = D1 ++ E1 := by
    dsimp only [W, S1, D1, E1, k1]
    exact Rotate.eq.AppendDrop__Take (U.take (d + 1)) 1
  have hD_E1 : D = E1 := by
    dsimp only [D]
    rw [hC0W, hk0, hW_DE]
    simp [hD1len]
  have hE_D1 : E = D1 := by
    dsimp only [E]
    rw [hC0W, hk0, hW_DE]
    simp [hD1len]
  have hDprod : D.prod = E1.prod := by rw [hD_E1]
  have hEprod : E.prod = D1.prod := by rw [hE_D1]
  have hS1append : S1 = E1 ++ D1 := by
    exact (List.take_append_drop k1 S1).symm
  have hUappend : U = S1 ++ T := by
    exact (List.take_append_drop (d + 1) U).symm
  have hUprod : U.prod = E1.prod * D1.prod * T.prod := by
    rw [hUappend, hS1append, List.prod_append, List.prod_append]
  have h1 : qK.val * Q + r.val = qX.val * V.prod + rX.val :=
    h_zval.symm.trans h_qrX
  have h_r2_val : r2.val = rX.val := rfl
  have h_rX_eq : rX.val = qE.val * T.prod + rE.val :=
    h_r2_val ▸ h_qErE
  have h_z_eq :
    qK.val * T.prod + r.val =
        (qX.val * W.prod + qE.val) * T.prod + rE.val :=
    transport_first hQ_T hVT.symm h_rX_eq h1
  have hr_lt_T : r.val < T.prod := hQ_T ▸ r.isLt
  have ⟨h_qK_qE, h_r_re⟩ :=
    uniq_mul_add hr_lt_T rE.isLt h_z_eq
  have h_j_lt_W : jC0.val < W.prod := hC0prod ▸ jC0.isLt
  have hqK_C : qK.val = qa.val * C0.prod + jC0.val := rfl
  have h_eqB :
    qa.val * W.prod + jC0.val = qX.val * W.prod + qE.val :=
    transport_second hC0prod hqK_C h_qK_qE
  have ⟨h_qa_qX, h_j_qE⟩ :=
    uniq_mul_add h_j_lt_W qE.isLt h_eqB
  have h_qe_lt_E1 : qe.val < E1.prod :=
    hDprod ▸ qe.isLt
  have hj_C : jC0.val = qd.val * D.prod + qe.val := rfl
  have h_q0_val : q0.val = qE.val :=
    Fin.val_cast hRotProd.symm qE
  have hqE_C : qE.val = qe1.val * E1.prod + re1.val :=
    h_q0_val.symm.trans h_qe1re1
  have h_eqC :
    qd.val * E1.prod + qe.val = qe1.val * E1.prod + re1.val :=
    transport_third hDprod hj_C h_j_qE hqE_C
  have ⟨h_qd_qe1, h_qe_re1⟩ :=
    uniq_mul_add h_qe_lt_E1 re1.isLt h_eqC
  have h_q_val : q.val = qa.val * B.prod + qb.val := h_qab
  have h_qb_val : qb.val = qe.val * E.prod + qd.val := h_qed
  apply congrArg X.data
  apply Fin.ext
  exact final_arith h_qr h_q_val h_qb_val
    (by rw [hDEprod, hDprod, hEprod]) hEprod hQ_T
    h_qa_qX h_qe_re1 h_qd_qe1 h_r_re hUprod


-- created on 2025-10-19
-- updated on 2026-12-18
