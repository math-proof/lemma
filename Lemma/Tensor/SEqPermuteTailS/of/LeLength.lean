import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
import Lemma.List.ProdRotate.eq.Prod
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Nat.EqMin.of.Ge
open List Bool Nat Tensor Vector Fin


@[path]
private lemma main
-- given
  (h : s.length ≤ n)
  (X : Tensor α s) :
-- imply
  X.permuteTail n ≃ X.permuteTail s.length := by
-- proof
  unfold Tensor.permuteTail
  simp
  apply SEq.of.SEqDataS.Eq
  ·
    simp [Sub.eq.Zero.of.Le h]
    rw [EqMin.of.Ge h]
  ·
    simp
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      rw [MulProdS.eq.ProdAppend]
    ·
      rw [MulProdS.eq.ProdAppend]
    ·
      apply SEq.of.All_EqGetS.Eq
      ·
        intro t
        have h_t := t.isLt
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        let ⟨h_q_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
        have h_q := q.isLt
        simp [Sub.eq.Zero.of.Le h] at h_q
        have h_r := r.isLt
        simp [GetFlatten.eq.Get.of.Eq_AddMul h_qr]
        have h_t : t < (s.take (s.length - s.length)).prod * ((s.drop (s.length - s.length)).rotate (s.length ⊓ s.length - 1)).prod := by
          simp [ProdRotate.eq.Prod] at h_t ⊢
          assumption
        let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_t
        let ⟨h_q'_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
        simp [ProdRotate.eq.Prod] at h_q_div h_q'_div
        simp [Sub.eq.Zero.of.Le h] at h_q_div
        have h_eq_r : r.val = r'.val := by grind
        have h_q' := q'.isLt
        have h_r' := r'.isLt
        simp at h_q'
        simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_r h_r'
        rw [GetFlatten.eq.Get.of.Eq_AddMul h_q'r']
        unfold Tensor.rotate
        simp [GetElem.getElem]
        repeat rw [GetCast.eq.Get.of.Eq.fin]
        ·
          let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r
          let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
          let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
          let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
          repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
          repeat rw [GetTranspose.eq.Get.fin]
          repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          apply congrArg
          simp [EqMin.of.Ge h]
          simp [Sub.eq.Zero.of.Le h]
          simp [h_q, h_q']
          simp at h_qₐ_div h_qₑ_div h_rₐ_mod h_rₑ_mod
          simp [Sub.eq.Zero.of.Le h] at h_qₐ_div h_rₐ_mod
          simp [EqMin.of.Ge h] at h_qₐ_div h_rₐ_mod
          have h_eq_r' : rₐ.val = rₑ.val := by grind
          simp [h_eq_r']
          grind
        ·
          rw [MulProdS.eq.ProdAppend]
          rw [Rotate.eq.AppendDrop__Take]
        ·
          rw [MulProdS.eq.ProdAppend]
          rw [Rotate.eq.AppendDrop__Take]
      ·
        simp [Sub.eq.Zero.of.Le h]
        simp [EqMin.of.Ge h]

@[path]
private lemma ndarray
-- given
  (h : s.length ≤ n)
  (X : NDArray α s) :
-- imply
  X.permuteTail n ≃ X.permuteTail s.length := by
-- proof
  unfold NDArray.permuteTail Function.map
  simp
  apply SEq.of.SEqDataS.Eq.ndarray
  ·
    simp [Sub.eq.Zero.of.Le h]
    rw [EqMin.of.Ge h]
  ·
    simp
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      rw [MulProdS.eq.ProdAppend]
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
        let ⟨h_q_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
        have h_q := q.isLt
        simp [Sub.eq.Zero.of.Le h] at h_q
        have h_r := r.isLt
        simp only [GetElem.fin]
        rw [flatten_at _ _ q r h_qr]
        have h_t : t < (s.take (s.length - s.length)).prod * ((s.drop (s.length - s.length)).rotate (s.length ⊓ s.length - 1)).prod := by
          simp [ProdRotate.eq.Prod] at h_t ⊢
          assumption
        let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_t
        let ⟨h_q'_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
        simp [ProdRotate.eq.Prod] at h_q_div h_q'_div
        simp [Sub.eq.Zero.of.Le h] at h_q_div
        have h_eq_r : r.val = r'.val := by grind
        have h_q' := q'.isLt
        have h_r' := r'.isLt
        simp at h_q'
        simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_r h_r'
        rw [flatten_at _ _ q' r' h_q'r']
        unfold NDArray.rotate
        dsimp
        repeat rw [hcastEval]
        ·
          let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r
          let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
          let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
          let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
          rw [flatten_at _ _ qₐ rₐ h_qₐrₐ]
          rw [flatten_at _ _ qₑ rₑ h_qₑrₑ]
          simp only [Function.transpose]
          rw [split_apply]
          rw [split_apply]
          apply congrArg X.data
          apply Fin.ext
          simp [EqMin.of.Ge h]
          simp [Sub.eq.Zero.of.Le h]
          simp [h_q, h_q']
          simp at h_qₐ_div h_qₑ_div h_rₐ_mod h_rₑ_mod
          simp [Sub.eq.Zero.of.Le h] at h_qₐ_div h_rₐ_mod
          simp [EqMin.of.Ge h] at h_qₐ_div h_rₐ_mod
          have h_eq_r' : rₐ.val = rₑ.val := by grind
          simp [h_eq_r']
          grind
        ·
          rw [MulProdS.eq.ProdAppend]
        ·
          rw [← Rotate.eq.AppendDrop__Take]
        ·
          rw [MulProdS.eq.ProdAppend]
        ·
          rw [← Rotate.eq.AppendDrop__Take]
      ·
        simp [Sub.eq.Zero.of.Le h]
        simp [EqMin.of.Ge h]


-- created on 2025-10-29
-- updated on 2026-12-19
