import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.List.DropPermute__Neg.eq.Drop
import Lemma.List.EqPermutePermute__Neg.of.In_Ioo_Length
import Lemma.List.GetTakePermute__Neg.eq.Get
import Lemma.List.ProdDropTake_Add_1.eq.Get.GtLength
import Lemma.List.ProdRotate.eq.Prod
import Lemma.List.ProdTake_Add_1.eq.Mul_ProdTake.GtLength
import Lemma.List.TailTakePermute__Neg.eq.Take
import Lemma.List.TakeTake.eq.Take.of.Gt
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.Nat.AddMul.lt.Mul.of.Lt.Lt
import Lemma.Nat.Div.eq.Zero.of.Lt
import Lemma.Nat.DivAddMul.eq.Add_Div.of.Gt_0
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Nat.ToNatSub_Neg.eq.Add_1
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open List Nat Bool Tensor Vector Fin Set
set_option maxHeartbeats 200000


@[path]
private lemma main
  [NeZero d]
  {s : List ℕ}
-- given
  (h : d < s.length - 1)
  (X : Tensor α s) :
-- imply
  (X.permute ⟨d, by grind⟩ (-d)).permute ⟨0, by simp; omega⟩ d ≃ X := by
-- proof
  have h_d := NeZero.pos d
  rw [@Tensor.Permute.eq.Ite (i := ⟨0, by simp; omega⟩) (d := d)]
  simp
  split_ifs
  ·
    omega
  ·
    have h_permute := EqPermutePermute__Neg.of.In_Ioo_Length (s := s) (i := d) (j := 0) ⟨by omega, by omega⟩
    simp at h_permute
    have h_lt_add_1 := LtAdd.of.Lt_Sub h
    apply SEqCast.of.SEq.Eq
    ·
      simp [Permute.eq.Append_AppendRotateTakeDrop]
    ·
      unfold Tensor.permuteHead
      simp
      apply SEq.of.SEqDataS.Eq
      ·
        rw [← Permute.eq.AppendRotateTake_Add_1_Drop.GtLength_0 (by simp; omega), h_permute]
      ·
        simp
        apply SEqCast.of.SEq.Eq
        ·
          rw [MulProdS.eq.ProdAppend]
        ·
          apply SEq.of.All_EqGetS.Eq
          ·
            intro t
            have h_t := t.isLt
            let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
            have h_q := q.isLt
            simp only [Rotate.eq.AppendDrop__Take] at h_q
            have := h_q
            simp only [ProdAppend.eq.MulProdS] at h_q
            have h_r := r.isLt
            simp [GetFlatten.eq.Get.of.Eq_AddMul h_qr]
            unfold Tensor.rotate
            simp only [GetElem.getElem]
            repeat rw [GetCast.eq.Get.of.Eq.fin]
            ·
              let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_q
              have h_q' := q'.isLt
              have h_r' := r'.isLt
              simp at h_q' h_r'
              rw [EqMin.of.Lt h_lt_add_1] at h_q' h_r'
              have h_1_lt : 1 < d + 1 := by omega
              simp [EqMod.of.Lt h_1_lt] at h_q' h_r'
              simp [TailTakePermute__Neg.eq.Take (s := s) (i := ⟨d, by grind⟩)] at h_q'
              rw [TakeTake.eq.Take.of.Gt h_1_lt] at h_r'
              rw [TakePermute__Neg.eq.ListGet] at h_r'
              simp at h_r'
              rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
              rw [GetTranspose.eq.Get.fin]
              repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
              rw [@Tensor.Permute.eq.Ite (i := ⟨d, by omega⟩) (d := -d)]
              simp
              split_ifs
              repeat omega
              simp
              have h_toNat := ToNatSub_Neg.eq.Add_1 d
              simp [EqMin.of.Lt h_lt_add_1]
              simp [EqMod.of.Lt h_1_lt]
              simp [DropPermute__Neg.eq.Drop (s := s) (i := ⟨d, by grind⟩)]
              simp [TailTakePermute__Neg.eq.Take (s := s) (i := ⟨d, by grind⟩)]
              have h_lt : (r' * (s.take d).prod + q') * (s.drop (d + 1)).prod + r < ((s.take (d + 1)).take ((s.take (d + 1)).length - (1 - -(d : ℤ)).toNat) ++ ((s.take (d + 1)).drop ((s.take (d + 1)).length - (1 - -(d : ℤ)).toNat)).rotate ((1 - -(d : ℤ)).toNat ⊓ (s.take (d + 1)).length - 1)).prod * (s.drop (d + 1)).prod := by
                rw [h_toNat]
                simp [EqMin.of.Lt h_lt_add_1]
                apply AddMul.lt.Mul.of.Lt.Lt
                ·
                  rw [ProdRotate.eq.Prod]
                  rw [ProdTake_Add_1.eq.Mul_ProdTake.GtLength]
                  apply AddMul.lt.Mul.of.Lt.Lt h_r' h_q'
                  omega
                ·
                  simp [DropPermute__Neg.eq.Drop (s := s) (i := ⟨d, by grind⟩)] at h_r
                  exact h_r
              rw [GetCast.eq.Get.of.Eq.fin]
              ·
                let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
                let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
                have h_qₐ := qₐ.isLt
                simp only [ProdAppend.eq.MulProdS] at h_qₐ
                rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
                unfold Tensor.permuteTail
                simp
                rw [GetCast.eq.Get.of.Eq.fin]
                ·
                  let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_qₐ
                  let ⟨h_qₑ_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
                  simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₑrₑ]
                  unfold Tensor.rotate
                  simp
                  have h_rₑ := rₑ.isLt
                  simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_rₑ
                  rw [GetCast.eq.Get.of.Eq.fin]
                  ·
                    let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_rₑ
                    let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
                    rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₕrₕ]
                    rw [GetTranspose.eq.Get.fin]
                    repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                    apply congrArg
                    simp only [h_toNat]
                    simp [EqMin.of.Lt h_lt_add_1]
                    simp [ProdDropTake_Add_1.eq.Get.GtLength (show d < s.length by omega)]
                    simp [h_qr]
                    simp [DropPermute__Neg.eq.Drop (s := s) (i := ⟨d, by grind⟩)]
                    simp only [h_toNat] at h_qₑ_div
                    simp [EqMin.of.Lt h_lt_add_1, ProdRotate.eq.Prod] at h_qₑ_div
                    simp only [h_toNat] at h_qₐ
                    simp [EqMin.of.Lt h_lt_add_1, ProdRotate.eq.Prod] at h_qₐ
                    simp [Div.eq.Zero.of.Lt h_qₐ] at h_qₑ_div
                    simp [h_qₑ_div] at h_qₑrₑ ⊢
                    simp only [h_toNat] at h_qₕ_div h_rₕ_mod
                    simp [EqMin.of.Lt h_lt_add_1] at h_qₕ_div h_rₕ_mod
                    rw [TakeTake.eq.Take.of.Gt (by omega)] at h_qₕ_div h_rₕ_mod
                    simp [h_qₕ_div, h_rₕ_mod, ← h_qₑrₑ]
                    simp at h_qₐ_div h_rₐ_mod
                    simp [DropPermute__Neg.eq.Drop (s := s) (i := ⟨d, by grind⟩)] at h_r
                    rw [EqMod.of.Lt (by omega)] at h_rₐ_mod
                    simp [h_rₐ_mod]
                    left
                    rw [DivAddMul.eq.Add_Div.of.Gt_0 (by omega)] at h_qₐ_div
                    simp [Div.eq.Zero.of.Lt h_r] at h_qₐ_div
                    simp [h_qₐ_div]
                    rw [DivAddMul.eq.Add_Div.of.Gt_0 (by omega)]
                    simp [Div.eq.Zero.of.Lt h_q', EqMod.of.Lt h_q']
                    simp [h_q'r']
                    left
                    simp [EqMin.of.Lt h_lt_add_1, EqMod.of.Lt h_1_lt]
                    rw [GetTakePermute__Neg.eq.Get]
                    simp
                  ·
                    rw [MulProdS.eq.ProdAppend]
                    rw [Rotate.eq.AppendDrop__Take]
                ·
                  rw [MulProdS.eq.ProdAppend]
              ·
                rw [h_toNat]
                rw [Permute__Neg.eq.Append_AppendRotateDropTake]
                simp [EqMin.of.Lt h_lt_add_1]
            ·
              rw [MulProdS.eq.ProdAppend]
            ·
              rw [Rotate.eq.AppendDrop__Take]
          ·
            rw [MulProdS.eq.ProdAppend]
            rw [← Permute.eq.AppendRotateTake_Add_1_Drop.GtLength_0 (by simp; omega), h_permute]

@[path]
private lemma ndarray
  [NeZero d]
  {s : List ℕ}
-- given
  (h : d < s.length - 1)
  (X : NDArray α s) :
-- imply
  (X.permute ⟨d, by grind⟩ (-d)).permute ⟨0, by simp; omega⟩ d ≃ X := by
-- proof
  have h_d := NeZero.pos d
  rw [Tensor.Permute.eq.Ite.ndarray (X.permute ⟨d, by grind⟩ (-d)) ⟨0, by simp; omega⟩ d]
  simp
  split_ifs
  ·
    omega
  ·
    have h_permute := EqPermutePermute__Neg.of.In_Ioo_Length (s := s) (i := d) (j := 0) ⟨by omega, by omega⟩
    simp at h_permute
    have h_lt_add_1 := LtAdd.of.Lt_Sub h
    apply SEqCast.of.SEq.Eq
    ·
      simp [Permute.eq.Append_AppendRotateTakeDrop]
    ·
      unfold NDArray.permuteHead
      simp
      apply SEq.of.SEqDataS.Eq.ndarray
      ·
        rw [← Permute.eq.AppendRotateTake_Add_1_Drop.GtLength_0 (by simp; omega), h_permute]
      ·
        simp
        apply SEqCast.of.SEq.Eq
        ·
          rw [MulProdS.eq.ProdAppend]
        ·
          apply Vector.SEq.of.All_EqGetS.Eq.fun
          ·
            intro t
            have hcastEval {β : Type _} {m p : ℕ} (h : m = p) (v : Fin m → β) (j : Fin p) :=
              GetCast.eq.Get.of.Eq.fun h v j
            have split_apply : ∀ {β : Type _} {S : List ℕ} {dd : ℕ} (v : Fin S.prod → β)
              (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
              Function.splitAt v dd ii jj =
                v ⟨ii.val * (S.drop dd).prod + jj.val,
                  by rw [← List.prod_take_mul_prod_drop S dd]; exact AddMul.lt.Mul ii jj⟩ := by
              intro β S dd v ii jj
              exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
            have flatten_at : ∀ {β : Type _} {m n : ℕ} (v : Fin m → Fin n → β) (idx : Fin (m * n))
              (qq : Fin m) (rr : Fin n) (hh : idx.val = qq.val * n + rr.val),
              Function.flatten v idx = v qq rr := by
              intro β m n v idx qq rr hh
              have h_k : idx = finProdFinEquiv (qq, rr) := by
                apply Fin.ext
                simp [hh, Nat.mul_comm, Nat.add_comm]
              simp [h_k, Function.flatten, Equiv.symm_apply_apply]
            have h_t := t.isLt
            let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
            have h_q := q.isLt
            simp only [Rotate.eq.AppendDrop__Take] at h_q
            have := h_q
            simp only [ProdAppend.eq.MulProdS] at h_q
            have h_r := r.isLt
            simp [GetFlatten.eq.Get.of.Eq_AddMul.fun h_qr]
            unfold NDArray.rotate
            dsimp
            repeat rw [hcastEval]
            ·
              let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_q
              have h_q' := q'.isLt
              have h_r' := r'.isLt
              simp at h_q' h_r'
              rw [EqMin.of.Lt h_lt_add_1] at h_q' h_r'
              have h_1_lt : 1 < d + 1 := by omega
              simp [EqMod.of.Lt h_1_lt] at h_q' h_r'
              simp [TailTakePermute__Neg.eq.Take (s := s) (i := ⟨d, by grind⟩)] at h_q'
              rw [TakeTake.eq.Take.of.Gt h_1_lt] at h_r'
              rw [TakePermute__Neg.eq.ListGet] at h_r'
              simp at h_r'
              rw [flatten_at _ _ q' r' h_q'r']
              simp only [Function.transpose]
              repeat rw [split_apply]
              rw [Tensor.Permute.eq.Ite.ndarray X ⟨d, by omega⟩ (-d)]
              simp
              split_ifs
              repeat omega
              simp
              have h_toNat := ToNatSub_Neg.eq.Add_1 d
              simp [EqMin.of.Lt h_lt_add_1]
              simp [EqMod.of.Lt h_1_lt]
              simp [DropPermute__Neg.eq.Drop (s := s) (i := ⟨d, by grind⟩)]
              simp [TailTakePermute__Neg.eq.Take (s := s) (i := ⟨d, by grind⟩)]
              have h_lt : (r' * (s.take d).prod + q') * (s.drop (d + 1)).prod + r < ((s.take (d + 1)).take ((s.take (d + 1)).length - (1 - -(d : ℤ)).toNat) ++ ((s.take (d + 1)).drop ((s.take (d + 1)).length - (1 - -(d : ℤ)).toNat)).rotate ((1 - -(d : ℤ)).toNat ⊓ (s.take (d + 1)).length - 1)).prod * (s.drop (d + 1)).prod := by
                rw [h_toNat]
                simp [EqMin.of.Lt h_lt_add_1]
                apply AddMul.lt.Mul.of.Lt.Lt
                ·
                  rw [ProdRotate.eq.Prod]
                  rw [ProdTake_Add_1.eq.Mul_ProdTake.GtLength]
                  apply AddMul.lt.Mul.of.Lt.Lt h_r' h_q'
                  omega
                ·
                  simp [DropPermute__Neg.eq.Drop (s := s) (i := ⟨d, by grind⟩)] at h_r
                  exact h_r
              rw [hcastEval]
              ·
                let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
                let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
                have h_qₐ := qₐ.isLt
                simp only [ProdAppend.eq.MulProdS] at h_qₐ
                rw [flatten_at _ _ qₐ rₐ h_qₐrₐ]
                unfold NDArray.permuteTail Function.map
                dsimp
                rw [hcastEval]
                ·
                  let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_qₐ
                  let ⟨h_qₑ_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
                  rw [flatten_at _ _ qₑ rₑ h_qₑrₑ]
                  unfold NDArray.rotate
                  dsimp
                  have h_rₑ := rₑ.isLt
                  simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_rₑ
                  rw [hcastEval]
                  ·
                    let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_rₑ
                    let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
                    erw [hcastEval]
                    rw [flatten_at _ _ qₕ rₕ h_qₕrₕ]
                    simp only [Function.transpose]
                    repeat rw [split_apply]
                    apply congrArg
                    simp only [h_toNat]
                    simp [EqMin.of.Lt h_lt_add_1]
                    simp [ProdDropTake_Add_1.eq.Get.GtLength (show d < s.length by omega)]
                    apply Fin.ext
                    change (↑qₑ * (s.take (d + 1)).prod + (↑rₕ * s[d] + ↑qₕ)) * (s.drop (d + 1)).prod + ↑rₐ = ↑t
                    rw [h_qr]
                    simp [DropPermute__Neg.eq.Drop (s := s) (i := ⟨d, by grind⟩)]
                    simp only [h_toNat] at h_qₑ_div
                    simp [EqMin.of.Lt h_lt_add_1, ProdRotate.eq.Prod] at h_qₑ_div
                    simp only [h_toNat] at h_qₐ
                    simp [EqMin.of.Lt h_lt_add_1, ProdRotate.eq.Prod] at h_qₐ
                    simp [Div.eq.Zero.of.Lt h_qₐ] at h_qₑ_div
                    simp [h_qₑ_div] at h_qₑrₑ ⊢
                    simp only [h_toNat] at h_qₕ_div h_rₕ_mod
                    simp [EqMin.of.Lt h_lt_add_1] at h_qₕ_div h_rₕ_mod
                    rw [TakeTake.eq.Take.of.Gt (by omega)] at h_qₕ_div h_rₕ_mod
                    simp [h_qₕ_div, h_rₕ_mod, ← h_qₑrₑ]
                    simp at h_qₐ_div h_rₐ_mod
                    simp [DropPermute__Neg.eq.Drop (s := s) (i := ⟨d, by grind⟩)] at h_r
                    rw [EqMod.of.Lt (by omega)] at h_rₐ_mod
                    simp [h_rₐ_mod]
                    left
                    rw [DivAddMul.eq.Add_Div.of.Gt_0 (by omega)] at h_qₐ_div
                    simp [Div.eq.Zero.of.Lt h_r] at h_qₐ_div
                    simp [h_qₐ_div]
                    rw [DivAddMul.eq.Add_Div.of.Gt_0 (by omega)]
                    simp [Div.eq.Zero.of.Lt h_q', EqMod.of.Lt h_q']
                    simp [h_q'r']
                    left
                    simp [EqMin.of.Lt h_lt_add_1, EqMod.of.Lt h_1_lt]
                    rw [GetTakePermute__Neg.eq.Get]
                    simp
                    rw [MulProdS.eq.ProdAppend]
                  ·
                    rw [Rotate.eq.AppendDrop__Take]
                ·
                  rw [MulProdS.eq.ProdAppend]
              ·
                rw [h_toNat]
                rw [Permute__Neg.eq.Append_AppendRotateDropTake]
                simp [EqMin.of.Lt h_lt_add_1]
            ·
              rw [MulProdS.eq.ProdAppend]
            ·
              rw [Rotate.eq.AppendDrop__Take]
          ·
            rw [MulProdS.eq.ProdAppend]
            rw [← Permute.eq.AppendRotateTake_Add_1_Drop.GtLength_0 (by simp; omega), h_permute]


-- created on 2025-10-26
-- updated on 2026-12-27
