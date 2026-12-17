import Lemma.List.Ne_Nil.is.GtLength_0
import Def.Data.Tensor.Permute
import Lemma.Fin.Any_Eq_AddMul.of.Lt_Mul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.List.EqRotate_1.of.LeLength_1
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.Get
open List Vector Bool Tensor Fin


/--
attribute generated:
- [path](?lemma=Tensor.SEqPermuteHead_1)
- [comm](?lemma=Tensor.SEq_PermuteHead_1)
-/
@[path, comm]
private lemma main
-- given
  (X : Tensor α s) :
-- imply
  X.permuteHead 1 ≃ X := by
-- proof
  if h_s : s = [] then
    subst h_s
    unfold Tensor.permuteHead
    apply SEq.of.SEqDataS.Eq (by simp)
    simp
    apply SEq.of.All_EqGetS.Eq (by simp)
    intro t
    fin_cases t
    simp only [GetElem.getElem]
    erw [GetFlatten.eq.Get.of.Eq_AddMul.fin (j := ⟨0, by simp⟩) (i := ⟨0, by simp⟩) (by simp)]
    unfold Tensor.rotate
    simp [Get]
    simp only [GetElem.getElem]
    erw [GetFlatten.eq.Get.of.Eq_AddMul.fin (j := ⟨0, by simp⟩) (i := ⟨0, by simp⟩) (by simp)]
    rw [GetTranspose.eq.Get.fin]
    repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    simp
  else
    have h_s := GtLength_0.of.Ne_Nil h_s
    have h_length : (s.take 1).length = 1 := by
      simp
      omega
    unfold Tensor.permuteHead
    apply SEq.of.SEqDataS.Eq
    ·
      rw [EqRotate_1.of.LeLength_1 (by simp)]
      apply EqAppendTake__Drop
    ·
      simp
      apply SEqCast.of.SEq.Eq (by simp)
      apply SEq.of.All_EqGetS.Eq
      ·
        intro t
        have h_t := t.isLt
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.of.Lt_Mul h_t
        have h_r := r.isLt
        simp at h_r
        have h_q := q.isLt
        simp [EqRotate_1.of.LeLength_1] at h_q
        simp [GetFlatten.eq.Get.of.Eq_AddMul h_qr]
        simp at h_t
        unfold Tensor.rotate
        simp [GetElem.getElem]
        rw [GetCast.eq.Get.of.Eq.fin]
        ·
          rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (j := ⟨0, by simp [h_length]⟩) (i := ⟨q, by simpa [h_length]⟩) (t := q) (by simp [h_length])]
          rw [GetTranspose.eq.Get.fin]
          repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          simp at h_qr
          simp
          simp [h_qr]
        ·
          simp [h_length]
          simp [EqRotate_1.of.LeLength_1]
      ·
        rw [EqRotate_1.of.LeLength_1 (by simp)]
        rw [MulProdS.eq.ProdAppend]
        rw [EqAppendTake__Drop]

@[path, comm]
private lemma ndarray
-- given
  (X : NDArray α s) :
-- imply
  X.permuteHead 1 ≃ X := by
-- proof
  simp only [NDArray.permuteHead]
  apply SEqCast.of.SEq.Eq (Vector := fun t => NDArray α t) (by cases s <;> simp)
  exact (SEq.is.Eq X X).mpr rfl


-- created on 2025-10-20
-- updated on 2026-12-17
