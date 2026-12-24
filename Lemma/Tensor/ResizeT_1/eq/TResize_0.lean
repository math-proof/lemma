import Lemma.Tensor.GetResize.as.ResizeGet.of.GtGet_0.GtVal_0
import Lemma.Tensor.GetT.eq.Select
import Lemma.Tensor.SelectResize.as.ResizeSelect.of.Lt
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq
open Bool Tensor


@[path]
private lemma main
  [Zero α]
-- given
  (X : Tensor α [n, m])
  (k : ℕ) :
-- imply
  Xᵀ.resize ⟨1, by simp⟩ k = (X.resize ⟨0, by grind⟩ k)ᵀ := by
-- proof
  apply Eq.of.SEq
  apply SEq.of.All_SEqGetS.Eq
  ·
    simp [List.set]
  ·
    intro i
    simp only [GetElem.getElem]
    conv_lhs => erw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin (by grind) (by grind) (d := ⟨1, by simp⟩)]
    conv_rhs => erw [GetT.eq.Select]
    simp
    apply SEqCast.of.SEq.Eq (by simp)
    apply SEq.of.All_SEqGetS.Eq
    ·
      simp
    ·
      intro j
      simp only [GetElem.getElem]
      conv_lhs => erw [GetT.eq.Select]
      apply SEqGetS.of.SEq.GtLength.fin (by simp [Tensor.length]) _ (i := j)
      apply ResizeSelect.as.SelectResize.of.Lt (d := ⟨1, by grind⟩) (by grind) X i k

@[path]
private lemma ndarray
  [Zero α]
-- given
  (X : NDArray α [n, m])
  (k : ℕ) :
-- imply
  X.T.resize ⟨1, by simp⟩ k = (X.resize ⟨0, by grind⟩ k).T := by
-- proof
  apply Eq.of.SEq
  apply SEq.of.All_SEqGetS.Eq.ndarray
  ·
    simp [List.set]
  ·
    intro i
    simp only [GetElem.getElem]
    change _ ≃ _
    refine (GetResize.as.ResizeGet.of.GtGet_0.GtVal_0.ndarray (i := ↑i) (d := ⟨1, by simp⟩) (by grind) (by grind) X.T k).trans ?_
    erw [GetT.eq.Select.ndarray (X := X.resize ⟨0, by grind⟩ k)]
    simp
    change Fin m at i
    simp only [GetElem.getElem]
    change (X.T.get i).resize ⟨0, by grind⟩ k ≃ (X.resize ⟨0, by grind⟩ k).select ⟨1, by grind⟩ i
    rw [GetT.eq.Select.ndarray (X := X) i]
    apply ResizeSelect.as.SelectResize.of.Lt.ndarray (d := ⟨1, by grind⟩) (by grind) X i k


-- created on 2026-07-30
-- updated on 2026-12-24
