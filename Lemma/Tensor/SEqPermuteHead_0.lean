import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Def.Data.Tensor.Permute
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetTranspose.eq.Get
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

@[path]
private lemma ndarray
-- given
  (X : NDArray α s) :
-- imply
  X.permuteHead 0 ≃ X := by
-- proof
  simp only [NDArray.permuteHead]
  apply SEqCast.of.SEq.Eq (Vector := fun t => NDArray α t) (by simp)
  exact (SEq.is.Eq X X).mpr rfl


-- created on 2025-10-20
-- updated on 2026-12-17
