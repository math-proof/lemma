import Lemma.Nat.AddMul.lt.Mul.of.Lt.Lt
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.List.RotateRotate.eq.Rotate_Add
import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop
import Lemma.List.Drop_SubLength.eq.Take.GeLength
import Lemma.List.ProdRotate.eq.Prod
import Lemma.List.ProdTake_1.eq.Get_0.GtLength_0
import Lemma.List.TakeRotate.eq.Drop.of.GeLength
import Lemma.Nat.EqMod.of.Lt
open Vector Tensor List Bool Nat Fin Set


@[path]
private lemma main
-- given
  (h : s.length > 1)
  (X : Tensor α s) :
-- imply
  (X.permuteHead s.length).permuteTail s.length ≃ X := by
-- proof
  have h_0 := Gt_0.of.Gt h
  unfold Tensor.permuteTail Tensor.permuteHead
  simp
  apply SEq.of.SEqDataS.Eq
  ·
    simp [show 1 + (s.length - 1) = s.length by omega]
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
        have h_r := r.isLt
        simp at h_r
        rw [Rotate_Add.eq.RotateRotate] at h_r
        rw [Rotate.eq.AppendDrop__Take.of.GeLength (n := s.length - 1) (by simp)] at h_r
        rw [ProdAppend.eq.MulProdS] at h_r
        simp [GetFlatten.eq.Get.of.Eq_AddMul h_qr]
        unfold Tensor.rotate
        simp [GetElem.getElem]
        repeat rw [GetCast.eq.Get.of.Eq.fin]
        ·
          let s₀ := (s.take s.length).rotate 1 ++ s.drop s.length
          let s' := s₀.drop (s₀.length - s.length)
          have h_rotate : s' = s.rotate 1 := by
            unfold s' s₀
            simp
          have h_length : (s.length ⊓ s₀.length - 1) % s'.length = s.length - 1 := by
            unfold s' s₀
            simp
          rw [← h_rotate, ← h_length] at h_r
          let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_r
          rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
          simp [show s₀.length = s.length by simp [s₀], show s'.length = s.length by simp [s', s₀]] at h_q'r'
          rw [GetTranspose.eq.Get.fin]
          rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          rw [GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop.fin]
          simp [Drop_SubLength.eq.Take.GeLength (s := s) (n := 1) (by omega)]
          simp [ProdRotate.eq.Prod]
          simp [ProdTake_1.eq.Get_0.GtLength_0 (by omega)]
          have h_q := q.isLt
          simp at h_q
          simp [h_q]
          have h_q' := q'.isLt
          conv_rhs at h_q' =>
            simp [s', s₀]
          rw [Drop_SubLength.eq.Take.GeLength (by omega)] at h_q'
          have := h_q'
          rw [ProdTake_1.eq.Get_0.GtLength_0 (by omega)] at h_q'
          have h_r' := r'.isLt
          conv_rhs at h_r' =>
            simp [s', s₀]
          rw [TakeRotate.eq.Drop.of.GeLength (by omega)] at h_r'
          simp at h_r'
          have h_prod : r' * s[0] + q' < (s.rotate 1).prod := by
            simp [Rotate.eq.AppendDrop__Take.of.GeLength (s := s) (n := 1) (by omega), ProdTake_1.eq.Get_0.GtLength_0 (by omega)]
            apply AddMul.lt.Mul.of.Lt.Lt <;>
              assumption
          rw [GetCast.eq.Get.of.Eq.fin]
          ·
            rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (j := ⟨0, by simp⟩) (i := ⟨r' * s[0] + q', by simp_all⟩) (by simp)]
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (j := ⟨q', by simpa [EqMod.of.Lt h]⟩) (i := ⟨r', by simpa [EqMod.of.Lt h]⟩)]
              ·
                rw [GetTranspose.eq.Get.fin]
                rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                rw [GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop.fin]
                simp [EqMod.of.Lt h]
                simp [h_q] at h_qr
                simp [h_qr]
                simp [s', s₀] at h_q'r'
                rw [TakeRotate.eq.Drop.of.GeLength (by omega)] at h_q'r'
                simp at h_q'r'
                simp_all
              ·
                simp [EqMod.of.Lt h]
                left
                rw [ProdTake_1.eq.Get_0.GtLength_0]
            ·
              rw [MulProdS.eq.ProdAppend]
              apply congrArg
              simp
              rw [Rotate.eq.AppendDrop__Take]
          ·
            simp
        ·
          rw [MulProdS.eq.ProdAppend]
          rw [← Rotate.eq.AppendDrop__Take]
      ·
        simp [show 1 + (s.length - 1) = s.length by omega]

@[path]
private lemma ndarray
-- given
  (h : s.length > 1)
  (X : NDArray α s) :
-- imply
  (X.permuteHead s.length).permuteTail s.length ≃ X := by
-- proof
  unfold NDArray.permuteTail NDArray.permuteHead Function.map
  simp
  apply SEq.of.SEqDataS.Eq.ndarray
  ·
    simp [show 1 + (s.length - 1) = s.length by omega]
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
        have h_r := r.isLt
        simp at h_r
        rw [Rotate_Add.eq.RotateRotate] at h_r
        rw [Rotate.eq.AppendDrop__Take.of.GeLength (n := s.length - 1) (by simp)] at h_r
        rw [ProdAppend.eq.MulProdS] at h_r
        simp only [GetElem.fin]
        rw [flatten_at _ _ q r h_qr]
        unfold NDArray.rotate
        dsimp
        repeat rw [hcastEval]
        ·
          let s₀ := (s.take s.length).rotate 1 ++ s.drop s.length
          let s' := s₀.drop (s₀.length - s.length)
          have h_rotate : s' = s.rotate 1 := by
            unfold s' s₀
            simp
          have h_length : (s.length ⊓ s₀.length - 1) % s'.length = s.length - 1 := by
            unfold s' s₀
            simp
          rw [← h_rotate, ← h_length] at h_r
          let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_r
          rw [flatten_at _ _ q' r' h_q'r']
          simp [show s₀.length = s.length by simp [s₀], show s'.length = s.length by simp [s', s₀]] at h_q'r'
          simp only [Function.transpose]
          rw [split_apply]
          rw [split_apply]
          simp [Drop_SubLength.eq.Take.GeLength (s := s) (n := 1) (by omega)]
          simp [ProdRotate.eq.Prod]
          have hs0 : s.length > 0 := by omega
          simp [ProdTake_1.eq.Get_0.GtLength_0 hs0]
          have h_q := q.isLt
          simp at h_q
          simp [h_q]
          have h_q' := q'.isLt
          conv_rhs at h_q' =>
            simp [s', s₀]
          rw [Drop_SubLength.eq.Take.GeLength (by omega)] at h_q'
          have := h_q'
          rw [ProdTake_1.eq.Get_0.GtLength_0 (by omega)] at h_q'
          have h_r' := r'.isLt
          conv_rhs at h_r' =>
            simp [s', s₀]
          rw [TakeRotate.eq.Drop.of.GeLength (by omega)] at h_r'
          simp at h_r'
          have h_prod : r' * s[0] + q' < (s.rotate 1).prod := by
            simp [Rotate.eq.AppendDrop__Take.of.GeLength (s := s) (n := 1) (by omega), ProdTake_1.eq.Get_0.GtLength_0 (by omega)]
            apply AddMul.lt.Mul.of.Lt.Lt <;>
              assumption
          rw [hcastEval]
          unfold Function.flatten
          erw [hcastEval]
          dsimp
          simp only [Function.transpose]
          rw [split_apply]
          rw [split_apply]
          apply congrArg X.data
          apply Fin.ext
          simp [Fin.val_cast, finProdFinEquiv]
          simp [h_q] at h_qr
          simp [s', s₀] at h_q'r'
          rw [TakeRotate.eq.Drop.of.GeLength (by omega)] at h_q'r'
          simp at h_q'r'
          simp [ProdRotate.eq.Prod] at h_q'r' ⊢
          simp [h_qr, h_q'r']
          have hmod1 : 1 % s.length = 1 := EqMod.of.Lt h
          rw [hmod1]
          rw [ProdTake_1.eq.Get_0.GtLength_0 hs0]
          have hs00 : 0 < s[0] := Nat.lt_of_le_of_lt (Nat.zero_le _) h_q'
          rw [Nat.mul_comm (↑r') s[0]]
          rw [Nat.mul_add_mod]
          rw [Nat.mul_add_div hs00]
          simp [Nat.mod_eq_of_lt h_q', Nat.div_eq_of_lt h_q', Nat.mod_one]
          rw [MulProdS.eq.ProdAppend]
          apply congrArg
          simp
          rw [Rotate.eq.AppendDrop__Take]
          rw [MulProdS.eq.ProdAppend]
          rw [← List.prod_append]
          simp
          rw [ProdRotate.eq.Prod]
        ·
          rw [MulProdS.eq.ProdAppend]
        ·
          rw [← Rotate.eq.AppendDrop__Take]


-- created on 2025-10-20
-- updated on 2026-12-19
