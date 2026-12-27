import Lemma.Tensor.DataCast.as.Data.of.Eq
import Lemma.List.Permute__Neg.of.Le
import Lemma.List.ProdTake_1.eq.Get_0.of.GtLength_0
import Lemma.Nat.EqMod_1'0
import Lemma.Nat.ToNatSub_Neg.eq.Add_1
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.SEqPermuteTail.of.Le_1
import Lemma.Tensor.SEqPermuteTailS.of.LeLength
open List Tensor Nat Bool Vector Fin Matrix
set_option maxHeartbeats 400000


/--
attribute generated:
- [path](?lemma=Tensor.SEqPermuteS__Neg.of.Le)
- [cast](?lemma=Tensor.Permute__Neg.eq.Cast.of.Le)
-/
@[path, cast]
private lemma main
  {i : Fin s.length}
  {d : ℕ}
-- given
  (h : i ≤ d)
  (X : Tensor α s) :
-- imply
  X.permute i (-d) ≃ X.permute i (-i) := by
-- proof
  if h_d : i = d then
    subst h_d
    rfl
  else
    have h_d := Gt.of.Ge.Ne h (by omega)
    rw [@Tensor.Permute.eq.Ite]
    simp
    have h_toNat := ToNatSub_Neg.eq.Add1 d
    have h_toNat_i := ToNatSub_Neg.eq.Add_1 i
    split_ifs with h_i0 h_pos? h_i h_length
    repeat omega
    apply SEqCast.of.SEq.Eq
    ·
      rw [h_toNat]
      rw [Permute__Neg.eq.Append_AppendRotateDropTake]
      simp [h_length]
      simp [show (s.length - (1 + d)) = 0 by omega]
      simp [show (s.length - 1 + 1) = s.length by omega]
      simp [show (s.length - 1 - d) = 0 by omega]
      apply congrArg
      omega
    ·
      rw [h_toNat]
      simp [@Tensor.Permute.eq.Ite]
      split_ifs with h_i0 h_pos
      ·
        apply SEq_Cast.of.SEq.Eq
        ·
          simp [h_i0]
          rw [EqPermute]
        ·
          have := SEqPermuteTailS.of.LeLength (n := 1 + d) (by omega) X
          apply this.trans
          apply SEqPermuteTail.of.Le_1
          omega
      ·
        omega
      ·
        apply SEq_Cast.of.SEq.Eq
        ·
          rw [h_toNat_i]
          rw [Permute__Neg.eq.Append_AppendRotateDropTake]
          simp [h_length]
          simp [show (s.length - (s.length - 1 + 1)) = 0 by omega]
          simp [show (s.length - 1 + 1) = s.length by omega]
        ·
          rw [h_toNat_i]
          rw [h_length]
          rw [show (s.length - 1 + 1) = s.length by omega]
          apply SEqPermuteTailS.of.LeLength
          omega
    ·
      apply SEq.of.SEqDataS.Eq
      ·
        apply Permute__Neg.of.Le
        omega
      ·
        simp
        apply SEqCast.of.SEq.Eq
        ·
          rw [h_toNat]
          rw [MulProdS.eq.ProdAppend]
          rw [Permute__Neg.eq.Append_AppendRotateDropTake]
          rw [EqMin.of.Ge (by simp; omega)]
          simp [show i + 1 - (1 + d) = i - d by omega]
          left
          left
          rw [EqMin.of.Ge (by omega)]
        ·
          rw [h_toNat]
          apply SEq.of.All_EqGetS.Eq
          ·
            intro t
            have h_t := t.isLt
            let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
            have h_q := q.isLt
            simp only [ProdAppend.eq.MulProdS] at h_q
            let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
            have h_r := r.isLt
            simp [GetFlatten.eq.Get.of.Eq_AddMul h_qr]
            simp [@Tensor.Permute.eq.Ite]
            split_ifs with h_i0 h_pos
            ·
              unfold Tensor.permuteTail
              simp
              have h_permute : s = (s.permute i (-i)) := by
                simp [h_i0, EqPermute]
              simp [DataCast.eq.Cast_Data.of.Eq h_permute]
              simp [h_i0, ProdTake_1.eq.Get_0.of.GtLength_0 (Gt_0 i), ← Prod.eq.Mul_ProdTail.of.GtLength_0] at h_t
              simp [GetElem.getElem]
              repeat rw [GetCast.eq.Get.of.Eq.fin]
              ·
                let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_q
                have h_q' := q'.isLt
                let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
                have h_r' := r'.isLt
                simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_r'
                rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
                unfold Tensor.rotate
                simp
                rw [GetCast.eq.Get.of.Eq.fin]
                ·
                  let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
                  have h_qₐ := qₐ.isLt
                  let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
                  have h_rₐ := rₐ.isLt
                  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
                  rw [GetTranspose.eq.Get.fin]
                  repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                  apply congrArg
                  simp [h_i0]
                  simp [h_i0] at h_qr h_q'_div h_qₐ_div h_rₐ_mod h_r'_mod h_q_div
                  simp [h_qr]
                  left
                  simp [h_q'_div]
                  simp [h_qₐ_div, h_rₐ_mod]
                  simp [EqMod_1'0]
                  simp [h_r'_mod]
                  simp [h_q_div]
                  simp [EqAddMulDiv]
                ·
                  rw [MulProdS.eq.ProdAppend]
                  rw [Rotate.eq.AppendDrop__Take]
              ·
                simp [h_permute]
              ·
                simp
            ·
              omega
            ·
              simp [GetElem.getElem]
              have h_t : t < ((s.take (i + 1)).take ((s.take (i + 1)).length - (1 - -(i : ℤ)).toNat) ++ ((s.take (i + 1)).drop ((s.take (i + 1)).length - (1 - -(i : ℤ)).toNat)).rotate ((1 - -(i : ℤ)).toNat ⊓ (s.take (i + 1)).length - 1)).prod * (s.drop (i + 1)).prod := by
                rw [h_toNat_i]
                rw [show (↑i + 1) ⊓ (s.take (i + 1)).length = i + 1 by simp]
                simp [ProdRotate.eq.Prod]
                simp [ProdRotate.eq.Prod] at h_t
                assumption
              rw [GetCast.eq.Get.of.Eq.fin]
              ·
                let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_t
                have h_q' := q'.isLt
                simp only [ProdAppend.eq.MulProdS] at h_q'
                let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
                have h_r' := r'.isLt
                have h_r_eq : r.val = r'.val := by grind
                rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
                unfold Tensor.permuteTail
                simp
                repeat rw [GetCast.eq.Get.of.Eq.fin]
                ·
                  let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_q
                  have h_rₐ := rₐ.isLt
                  let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
                  let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_q'
                  have h_rₑ := rₑ.isLt
                  simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_rₐ h_rₑ
                  let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
                  repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
                  unfold Tensor.rotate
                  simp
                  repeat rw [GetCast.eq.Get.of.Eq.fin]
                  ·
                    let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_rₐ
                    let ⟨qᵢ, rᵢ, h_qᵢrᵢ⟩ := Any_Eq_AddMul.Lt_Mul h_rₑ
                    let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
                    let ⟨h_qᵢ_div, h_rᵢ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qᵢrᵢ
                    repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
                    repeat rw [GetTranspose.eq.Get.fin]
                    repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                    apply congrArg
                    simp only [h_toNat_i] at h_qₑ_div h_rₐ_mod h_rₑ_mod h_qᵢ_div h_rᵢ_mod ⊢
                    simp [ProdRotate.eq.Prod] at h_qₐ_div h_qₑ_div h_rₐ_mod h_rₑ_mod
                    simp at h_qₐ_div h_rₐ_mod h_rₑ_mod h_qₕ_div h_qᵢ_div h_rₕ_mod h_rᵢ_mod ⊢
                    simp [show i + 1 - (1 + d) = i - d by omega] at h_qₐ_div h_rₐ_mod h_qₕ_div h_rₕ_mod ⊢
                    simp [show i - d = 0 by omega] at h_qₐ_div h_rₐ_mod h_qₕ_div h_rₕ_mod ⊢
                    simp [show (1 + d) ⊓ (i + 1) = i + 1 by omega] at h_qₕ_div h_rₕ_mod ⊢
                    have h_qₐₑ_eq : qₐ.val = qₑ.val := by grind
                    have h_rₐₑ_eq : rₐ.val = rₑ.val := by grind
                    have h_qₕᵢ_eq : qₕ.val = qᵢ.val := by grind
                    have h_rₕᵢ_eq : rₕ.val = rᵢ.val := by grind
                    simp [h_qₐₑ_eq, h_r_eq, h_rₕᵢ_eq, h_qₕᵢ_eq]
                  ·
                    rw [MulProdS.eq.ProdAppend]
                    rw [Rotate.eq.AppendDrop__Take]
                  ·
                    rw [MulProdS.eq.ProdAppend]
                    rw [Rotate.eq.AppendDrop__Take]
                ·
                  rw [MulProdS.eq.ProdAppend]
                ·
                  rw [MulProdS.eq.ProdAppend]
              ·
                rw [h_toNat_i]
                rw [show (↑i + 1) ⊓ (s.take (i + 1)).length = i + 1 by simp]
                simp [Permute__Neg.eq.Append_AppendRotateDropTake]
          ·
            simp [show i + 1 - (1 + d) = i - d by omega]
            simp [show (1 + d) ⊓ (i + 1) = i + 1 by omega]
            simp [show i - d = 0 by omega]
            simp [Permute__Neg.eq.Append_AppendRotateDropTake]

@[path, cast]
private lemma ndarray
  {i : Fin s.length}
  {d : ℕ}
-- given
  (h : i ≤ d)
  (X : NDArray α s) :
-- imply
  X.permute i (-d) ≃ X.permute i (-i) := by
-- proof
  if h_d : i = d then
    subst h_d
    rfl
  else
    have h_d := Gt.of.Ge.Ne h (by omega)
    rw [@Tensor.Permute.eq.Ite.ndarray]
    simp
    have h_toNat := ToNatSub_Neg.eq.Add1 d
    have h_toNat_i := ToNatSub_Neg.eq.Add_1 i
    split_ifs with h_i0 h_pos? h_i h_length
    repeat omega
    apply SEqCast.of.SEq.Eq
    ·
      rw [h_toNat]
      rw [Permute__Neg.eq.Append_AppendRotateDropTake]
      simp [h_length]
      simp [show (s.length - (1 + d)) = 0 by omega]
      simp [show (s.length - 1 + 1) = s.length by omega]
      simp [show (s.length - 1 - d) = 0 by omega]
      apply congrArg
      omega
    ·
      rw [h_toNat]
      simp [@Tensor.Permute.eq.Ite.ndarray]
      split_ifs with h_i0 h_pos
      ·
        apply SEq_Cast.of.SEq.Eq
        ·
          simp [h_i0]
          rw [EqPermute]
        ·
          have := SEqPermuteTailS.of.LeLength.ndarray (n := 1 + d) (by omega) X
          apply this.trans
          apply SEqPermuteTail.of.Le_1.ndarray
          omega
      ·
        omega
      ·
        apply SEq_Cast.of.SEq.Eq
        ·
          rw [h_toNat_i]
          rw [Permute__Neg.eq.Append_AppendRotateDropTake]
          simp [h_length]
          simp [show (s.length - (s.length - 1 + 1)) = 0 by omega]
          simp [show (s.length - 1 + 1) = s.length by omega]
        ·
          rw [h_toNat_i]
          rw [h_length]
          rw [show (s.length - 1 + 1) = s.length by omega]
          apply SEqPermuteTailS.of.LeLength.ndarray
          omega
    ·
      apply SEq.of.SEqDataS.Eq.ndarray
      ·
        apply Permute__Neg.of.Le
        omega
      ·
        simp
        apply SEqCast.of.SEq.Eq
        ·
          rw [h_toNat]
          rw [MulProdS.eq.ProdAppend]
          rw [Permute__Neg.eq.Append_AppendRotateDropTake]
          rw [EqMin.of.Ge (by simp; omega)]
          simp [show i + 1 - (1 + d) = i - d by omega]
          left
          left
          rw [EqMin.of.Ge (by omega)]
        ·
          rw [h_toNat]
          apply SEq.of.All_EqGetS.Eq.fun
          ·
            intro t
            have flatten_at : ∀ {β : Type _} {m n : ℕ} (v : Fin m → Fin n → β) (idx : Fin (m * n))
              (qq : Fin m) (rr : Fin n) (hh : idx.val = qq.val * n + rr.val),
              Function.flatten v idx = v qq rr := by
              intro β m n v idx qq rr hh
              have h_k : idx = finProdFinEquiv (qq, rr) := by
                apply Fin.ext
                simp [hh, Nat.mul_comm, Nat.add_comm]
              simp [h_k, Function.flatten, Equiv.symm_apply_apply]
            have flatten_at' : ∀ {β : Type _} {m n : ℕ} {qq : Fin m} {rr : Fin n}
              {v : Fin m → Fin n → β} {idx : Fin (m * n)}
              (hh : idx.val = qq.val * n + rr.val),
              Function.flatten v idx = v qq rr := by
              intro β m n qq rr v idx hh
              exact flatten_at v idx qq rr hh
            have split_apply : ∀ {β : Type _} {S : List ℕ} {dd : ℕ}
              (v : Fin S.prod → β) (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
              Function.splitAt v dd ii jj =
                v ⟨ii.val * (S.drop dd).prod + jj.val,
                  by rw [← List.prod_take_mul_prod_drop S dd]; exact AddMul.lt.Mul ii jj⟩ := by
              intro β S dd v ii jj
              exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
            have h_t := t.isLt
            let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
            have h_q := q.isLt
            simp only [ProdAppend.eq.MulProdS] at h_q
            let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
            have h_r := r.isLt
            simp [GetFlatten.eq.Get.of.Eq_AddMul.fun h_qr]
            simp [@Tensor.Permute.eq.Ite.ndarray]
            split_ifs with h_i0 h_pos
            ·
              unfold NDArray.permuteTail Function.map
              simp
              have h_permute : s = (s.permute i (-i)) := by
                simp [h_i0, EqPermute]
              rw [DataCast.eq.Cast_Data.of.Eq.ndarray h_permute]
              simp [h_i0, ProdTake_1.eq.Get_0.of.GtLength_0 (Gt_0 i), ← Prod.eq.Mul_ProdTail.of.GtLength_0] at h_t
              repeat rw [GetCast.eq.Get.of.Eq.fun]
              ·
                let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_q
                have h_q' := q'.isLt
                let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
                have h_r' := r'.isLt
                simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_r'
                rw [flatten_at _ _ q' r' (by simpa using h_q'r')]
                unfold NDArray.rotate
                simp
                rw [GetCast.eq.Get.of.Eq.fun]
                ·
                  let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
                  have h_qₐ := qₐ.isLt
                  let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
                  have h_rₐ := rₐ.isLt
                  rw [flatten_at _ _ qₐ rₐ (by simpa using h_qₐrₐ)]
                  simp only [Function.transpose]
                  repeat rw [split_apply]
                  apply congrArg
                  simp [h_i0]
                  simp [h_i0] at h_qr h_q'_div h_qₐ_div h_rₐ_mod h_r'_mod h_q_div
                  apply Fin.ext
                  change (↑q' * (s.take 1).prod + (↑rₐ * (s.take 1).prod + ↑qₐ)) * s.tail.prod + ↑r = ↑t
                  rw [h_qr]
                  have hs : 1 ≤ s.length := by have := i.isLt; omega
                  have hq'0 : (q' : ℕ) = 0 := by
                    have h := q'.isLt
                    simp [h_i0] at h
                    omega
                  have hrₐ0 : (rₐ : ℕ) = 0 := by
                    have h := rₐ.isLt
                    simp [h_i0, hs] at h
                    omega
                  have hqeq : (q : ℕ) = (qₐ : ℕ) := by
                    have h1 := h_q'r'
                    have h2 := h_qₐrₐ
                    simp [h_i0] at h1 h2
                    simp [hq'0, hrₐ0] at h1 h2
                    omega
                  rw [hqeq]
                  simp [hq'0, hrₐ0]
                ·
                  rw [MulProdS.eq.ProdAppend]
                  rw [Rotate.eq.AppendDrop__Take]
              ·
                simp [h_permute]
              ·
                simp
            ·
              omega
            ·
              dsimp only
              have h_t : t < ((s.take (i + 1)).take ((s.take (i + 1)).length - (1 - -(i : ℤ)).toNat) ++ ((s.take (i + 1)).drop ((s.take (i + 1)).length - (1 - -(i : ℤ)).toNat)).rotate ((1 - -(i : ℤ)).toNat ⊓ (s.take (i + 1)).length - 1)).prod * (s.drop (i + 1)).prod := by
                rw [h_toNat_i]
                rw [show (↑i + 1) ⊓ (s.take (i + 1)).length = i + 1 by simp]
                simp [ProdRotate.eq.Prod]
                simp [ProdRotate.eq.Prod] at h_t
                assumption
              rw [GetCast.eq.Get.of.Eq.fun]
              ·
                let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_t
                have h_q' := q'.isLt
                simp only [ProdAppend.eq.MulProdS] at h_q'
                let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
                have h_r' := r'.isLt
                have h_r_eq : r.val = r'.val := by grind
                rw [flatten_at _ _ q' r' h_q'r']
                unfold NDArray.permuteTail Function.map
                simp
                repeat rw [GetCast.eq.Get.of.Eq.fun]
                ·
                  let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_q
                  have h_rₐ := rₐ.isLt
                  let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
                  let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_q'
                  have h_rₑ := rₑ.isLt
                  simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_rₐ h_rₑ
                  let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
                  repeat rw [flatten_at' (by assumption)]
                  unfold NDArray.rotate
                  simp
                  repeat rw [GetCast.eq.Get.of.Eq.fun]
                  ·
                    let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_rₐ
                    let ⟨qᵢ, rᵢ, h_qᵢrᵢ⟩ := Any_Eq_AddMul.Lt_Mul h_rₑ
                    let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
                    let ⟨h_qᵢ_div, h_rᵢ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qᵢrᵢ
                    repeat rw [flatten_at' (by assumption)]
                    simp only [Function.transpose]
                    repeat rw [split_apply]
                    apply congrArg
                    simp only [h_toNat_i] at h_qₑ_div h_rₐ_mod h_rₑ_mod h_qᵢ_div h_rᵢ_mod ⊢
                    simp [ProdRotate.eq.Prod] at h_qₐ_div h_qₑ_div h_rₐ_mod h_rₑ_mod
                    simp at h_qₐ_div h_rₐ_mod h_rₑ_mod h_qₕ_div h_qᵢ_div h_rₕ_mod h_rᵢ_mod ⊢
                    simp [show i + 1 - (1 + d) = i - d by omega] at h_qₐ_div h_rₐ_mod h_qₕ_div h_rₕ_mod ⊢
                    simp [show i - d = 0 by omega] at h_qₐ_div h_rₐ_mod h_qₕ_div h_rₕ_mod ⊢
                    simp [show (1 + d) ⊓ (i + 1) = i + 1 by omega] at h_qₐ_div h_rₐ_mod h_qₕ_div h_rₕ_mod ⊢
                    have h_qₐₑ_eq : qₐ.val = qₑ.val := by grind
                    have h_rₐₑ_eq : rₐ.val = rₑ.val := by grind
                    have h_qₕᵢ_eq : qₕ.val = qᵢ.val := by grind
                    have h_rₕᵢ_eq : rₕ.val = rᵢ.val := by grind
                    simp [h_qₐₑ_eq, h_r_eq, h_rₕᵢ_eq, h_qₕᵢ_eq]
                  ·
                    rw [MulProdS.eq.ProdAppend]
                    rw [Rotate.eq.AppendDrop__Take]
                  ·
                    rw [MulProdS.eq.ProdAppend]
                    rw [Rotate.eq.AppendDrop__Take]
                ·
                  rw [MulProdS.eq.ProdAppend]
                ·
                  rw [MulProdS.eq.ProdAppend]
              ·
                rw [h_toNat_i]
                rw [show (↑i + 1) ⊓ (s.take (i + 1)).length = i + 1 by simp]
                simp [Permute__Neg.eq.Append_AppendRotateDropTake]
          ·
            simp [show i + 1 - (1 + d) = i - d by omega]
            simp [show (1 + d) ⊓ (i + 1) = i + 1 by omega]
            simp [show i - d = 0 by omega]
            simp [Permute__Neg.eq.Append_AppendRotateDropTake]


-- created on 2025-10-30
-- updated on 2026-12-21
