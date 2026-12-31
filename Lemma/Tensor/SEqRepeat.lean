import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Def.Tensor.Tensor_Set.Nat.FinLength
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetRepeat.eq.Get_Mod
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Bool Fin Tensor Vector Nat Set


/--
attribute generated:
- [path](?lemma=Tensor.SEqRepeat)
- [cast](?lemma=Tensor.Repeat.eq.Cast)
- [subst 1](?lemma=Tensor.SEqRepeat.of.Eq_1)
-/
@[path, cast, subst 1]
private lemma main
-- given
  (X : Tensor α s)
  (d : Fin s.length) :
-- imply
  X.repeat d 1 ≃ X := by
-- proof
  unfold Tensor.repeat
  apply SEq.of.SEqDataS.Eq
  ·
    simp
  ·
    simp
    apply SEqCast.of.SEq.Eq
    ·
      simp
    ·
      apply SEq.of.All_EqGetS.Eq.fin
      ·
        intro t
        have h_t := t.isLt
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
        simp [GetRepeat.eq.Get_Mod.fin]
        simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
        have h_r := r.isLt
        conv_rhs at h_r => simp
        simp [Nat.mod_eq_of_lt h_r]
        simp [h_qr]
      ·
        simp

@[path, cast, subst 1]
private lemma ndarray
-- given
  (X : NDArray α s)
  (d : Fin s.length) :
-- imply
  X.repeat d 1 ≃ X := by
-- proof
  unfold NDArray.repeat
  apply SEq.of.SEqDataS.Eq.ndarray
  ·
    simp
  ·
    simp
    apply SEqCast.of.SEq.Eq
    ·
      simp
    ·
      apply Vector.SEq.of.All_EqGetS.Eq.fun (by simp)
      intro t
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
      simp only [GetElem.fin]
      rw [flatten_at _ _ q r h_qr]
      rw [GetRepeat.eq.Get_Mod.fun]
      unfold Function.splitAt
      apply congrArg X.data
      apply Fin.ext
      have h_r := r.isLt
      conv_rhs at h_r => simp
      simp [Nat.mod_eq_of_lt h_r]
      simp at h_qr
      rw [Nat.mul_comm (s.drop ↑d).prod, Nat.add_comm, ← h_qr]


-- created on 2026-01-13
-- updated on 2026-12-19
