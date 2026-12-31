import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.EqFlattenSplitAt
import Lemma.Bool.SEq.is.SEqCast.of.Eq
open Tensor Vector Bool


@[path]
private lemma main
-- given
  (X : Tensor α s) :
-- imply
  X.permuteHead 0 ≃ X := by
-- proof
  unfold Tensor.permuteHead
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
    erw [GetFlatten.eq.Get.of.Eq_AddMul (n := s.prod) (m := ([].rotate 1).prod) (i := ⟨0, by simp⟩) (j := ⟨t, by simpa⟩) (t := t) (by simp)]
    unfold Tensor.rotate
    simp
    simp only [GetElem.getElem]
    erw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := ⟨0, by simp⟩) (j := ⟨0, by simp⟩) (by simp)]
    erw [GetTranspose.eq.Get.fin]
    repeat erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    simp

private lemma hcastEval'
  {m p : ℕ}
-- given
  (h : m = p)
  (v : Fin m → β)
  (j : Fin p) :
-- imply
  cast (congrArg (fun k => Fin k → β) h) v j = v[j.cast h.symm] := by
-- proof
  subst h
  rfl

private lemma rotNilData
-- given
  (Y : NDArray β []) :
-- imply
  (Y.rotate 1).data = Y.data := by
-- proof
  funext t
  fin_cases t
  simp only [NDArray.rotate]
  erw [hcastEval' (by simp)]
  unfold Function.flatten Function.splitAt
  apply congrArg Y.data
  apply Fin.ext
  simp [finProdFinEquiv, Fin.divNat, Fin.modNat]

@[path]
private lemma ndarray
-- given
  (X : NDArray α s) :
-- imply
  X.permuteHead 0 ≃ X := by
-- proof
  let R : NDArray (Fin (s.drop 0).prod → α) [] := ⟨Function.splitAt X.data 0⟩
  apply SEq.of.SEqDataS.Eq.ndarray (by simp)
  apply SEqCast.of.SEq.Eq (Vector := fun k => Fin k → α) (by simp)
  change @SEq ℕ (fun k => Fin k → α) _ _ (Function.flatten (R.rotate 1).data) X.data
  rw [rotNilData]
  exact EqFlattenSplitAt.fun X.data 0


-- created on 2025-10-20
-- updated on 2026-12-17
