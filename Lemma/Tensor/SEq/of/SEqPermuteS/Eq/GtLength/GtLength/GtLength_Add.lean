import Lemma.Tensor.SEqPermutePermute.of.GtLength_Add
open Tensor Int


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h_d : s.length > i + d)
  (h_i : s.length > i)
  (h_i' : i' < s'.length)
  (h_eq : i = i')
  (h : A.permute ⟨i, h_i⟩ d ≃ B.permute ⟨i', h_i'⟩ d) :
-- imply
  A ≃ B := by
-- proof
  have h_length := Length.of.SEq.shape h
  simp at h_length
  have h : (A.permute ⟨i, h_i⟩ d).permute ⟨i + d, by simp; omega⟩ (-d) ≃ (B.permute ⟨i', h_i'⟩ d).permute ⟨i' + d, by simp [← h_eq]; omega⟩ (-d) := by
    apply SEqPermuteS.of.SEq.Eq.Eq.GtLength _ _ rfl h
    simp [← h_eq]
  have h_A := SEqPermutePermute.of.GtLength_Add h_d A (d := d)
  have : (A.permute ⟨i, by omega⟩ d).permute ⟨i + d, by simp; omega⟩ (-d) ≃ (A.permute ⟨i, by omega⟩ d).permute ⟨i + d, by simp; omega⟩ (-d) := by
    apply SEqPermuteS.of.SEq.Eq.Eq.GtLength _ (by rfl)
    omega
    rfl
  have h_A := h_A.symm.trans this
  have h_B := SEqPermutePermute.of.GtLength_Add (show i' + d < s'.length by omega) B
  have : (B.permute ⟨i', by omega⟩ d).permute ⟨i' + d, by simp; omega⟩ (-d) ≃ (B.permute ⟨i', by omega⟩ d).permute ⟨i' + d, by simp; omega⟩ (-d) := by
    apply SEqPermuteS.of.SEq.Eq.Eq.GtLength _ (by rfl)
    omega
    rfl
  exact (h_A.trans h).trans (h_B.symm.trans this).symm

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h_d : s.length > i + d)
  (h_i : s.length > i)
  (h_i' : i' < s'.length)
  (h_eq : i = i')
  (h : A.permute ⟨i, h_i⟩ d ≃ B.permute ⟨i', h_i'⟩ d) :
-- imply
  A ≃ B := by
-- proof
  have h_length := Length.of.SEq.ndarray_shape h
  simp at h_length
  have h : (A.permute ⟨i, h_i⟩ d).permute ⟨i + d, by simp; omega⟩ (-d) ≃ (B.permute ⟨i', h_i'⟩ d).permute ⟨i' + d, by simp [← h_eq]; omega⟩ (-d) := by
    apply SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray _ _ rfl h
    simp [← h_eq]
  have h_A := SEqPermutePermute.of.GtLength_Add.ndarray h_d A (d := d)
  have : (A.permute ⟨i, by omega⟩ d).permute ⟨i + d, by simp; omega⟩ (-d) ≃ (A.permute ⟨i, by omega⟩ d).permute ⟨i + d, by simp; omega⟩ (-d) := by
    apply SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray _ (by rfl)
    omega
    rfl
  have h_A := h_A.symm.trans this
  have h_B := SEqPermutePermute.of.GtLength_Add.ndarray (show i' + d < s'.length by omega) B
  have : (B.permute ⟨i', by omega⟩ d).permute ⟨i' + d, by simp; omega⟩ (-d) ≃ (B.permute ⟨i', by omega⟩ d).permute ⟨i' + d, by simp; omega⟩ (-d) := by
    apply SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray _ (by rfl)
    omega
    rfl
  exact (h_A.trans h).trans (h_B.symm.trans this).symm


-- created on 2025-10-30
-- updated on 2026-12-24
