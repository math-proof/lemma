import Lemma.Vector.GetCast.eq.Get.of.Eq
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.Get
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
open Tensor Vector Bool


@[path]
private lemma main
-- given
  (X : Tensor α s) :
-- imply
  X.permuteTail 0 ≃ X := by
-- proof
  unfold Tensor.permuteTail
  apply SEq.of.SEqDataS.Eq
  ·
    simp
  ·
    simp
    apply SEqCast.of.SEq.Eq (by simp)
    apply SEq.of.All_EqGetS.Eq (by simp)
    intro t
    have h_t := t.isLt
    simp at h_t
    simp only [GetElem.getElem]
    rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := ⟨t, by simpa⟩) (j := ⟨0, by simp⟩) (by simp)]
    simp [Get]
    unfold Tensor.rotate
    simp
    simp only [GetElem.getElem]
    rw [GetCast.eq.Get.of.Eq.fin (by simp)]
    rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := ⟨0, by simp⟩) (j := ⟨0, by simp⟩) (by simp)]
    rw [GetTranspose.eq.Get.fin]
    repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    simp

@[path]
private lemma ndarray
-- given
  (X : NDArray α s) :
-- imply
  X.permuteTail 0 ≃ X := by
-- proof
  unfold NDArray.permuteTail Function.map
  apply SEq.of.SEqDataS.Eq.ndarray
  ·
    simp
  ·
    simp
    apply SEqCast.of.SEq.Eq (by simp)
    apply Vector.SEq.of.All_EqGetS.Eq.fun (by simp)
    intro t
    have hcastEval {β : Type _} {m p : ℕ} (h : m = p) (v : Fin m → β) (j : Fin p) :=
      GetCast.eq.Get.of.Eq.fun h v j
    have flatten_at : ∀ {β : Type _} {m n : ℕ} (v : Fin m → Fin n → β) (idx : Fin (m * n))
      (qq : Fin m) (rr : Fin n) (hh : idx.val = qq.val * n + rr.val),
      Function.flatten v idx = v qq rr := by
      intro β m n v idx qq rr hh
      have h_k : idx = finProdFinEquiv (qq, rr) := by
        apply Fin.ext
        simp [hh, Nat.mul_comm, Nat.add_comm]
      simp [h_k, Function.flatten, Equiv.symm_apply_apply]
    have h_t := t.isLt
    simp at h_t
    simp only [GetElem.fin]
    rw [flatten_at _ _ ⟨t, by simpa⟩ ⟨0, by simp⟩ (by simp)]
    unfold NDArray.rotate
    dsimp
    repeat rw [hcastEval]
    ·
      have htake : 0 < ((s.drop s.length).take ((0 ⊓ s.length - 1) % (s.drop s.length).length)).prod := by
        have : ((s.drop s.length).take ((0 ⊓ s.length - 1) % (s.drop s.length).length)).prod = [].prod := by
          simp
        rw [this]
        simp
      have hdrop : 0 < ((s.drop s.length).drop ((0 ⊓ s.length - 1) % (s.drop s.length).length)).prod := by
        have : ((s.drop s.length).drop ((0 ⊓ s.length - 1) % (s.drop s.length).length)).prod = [].prod := by
          simp
        rw [this]
        simp
      rw [flatten_at _ _ ⟨0, hdrop⟩ ⟨0, htake⟩ (by simp)]
      unfold Function.transpose
      unfold Function.splitAt
      apply congrArg X.data
      apply Fin.ext
      simp
    ·
      simp
    ·
      simp


-- created on 2025-10-20
-- updated on 2026-12-19
