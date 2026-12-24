import Lemma.Int.EqNegToNatNeg.of.Lt_0
import Lemma.Tensor.SEq.of.SEqPermuteS.Eq.GtLength.GtLength.Ge
import Lemma.Tensor.SEq.of.SEqPermuteS.Eq.GtLength.GtLength.GtLength_Add
import Lemma.Tensor.SEqPermuteS__Neg.of.Le
import Lemma.Tensor.SEqPermuteS.of.Add.ge.SubLength_1
open Tensor Int


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h_i : s.length > i)
  (h_i' : i' < s'.length)
  (h_eq : i = i')
  (h : A.permute ⟨i, h_i⟩ d ≃ B.permute ⟨i', h_i'⟩ d) :
-- imply
  A ≃ B := by
-- proof
  have h_length := Length.of.SEq.shape h
  if h_d : d ≥ 0 then
    simp at h_length
    have h_toNat := EqToNat.of.Ge_0 h_d
    if h_d : i + d.toNat < s.length then
      apply SEq.of.SEqPermuteS.Eq.GtLength.GtLength.GtLength_Add h_d h_i h_i' h_eq (h_toNat.symm ▸ h)
    else
      simp at h_d
      have h_A := SEqPermuteS.of.Add.ge.SubLength_1 (i := ⟨i, by grind⟩) (d := d.toNat) (by simp; omega) A
      rw [h_toNat] at h_A
      have h := h.symm.trans h_A
      have h_B := SEqPermuteS.of.Add.ge.SubLength_1 (i := ⟨i, by grind⟩) (d := d.toNat) (by simp; omega) B
      rw [h_toNat] at h_B
      have := SEqPermuteS.of.SEq.Eq.Eq.GtLength (i := i) (i' := i') (d := d) (d' := d) (A := B) (B := B) (by omega) (by omega) (by rfl) (by rfl)
      have h_B := this.symm.trans h_B
      have h := h.symm.trans h_B
      simp at h
      apply SEq.of.SEqPermuteS.Eq.GtLength.GtLength.GtLength_Add (d := s.length - 1 - i) _ h_i h_i' h_eq
      ·
        have := SEqPermuteS.of.SEq.Eq.Eq.GtLength (i := i') (i' := i) (d := (s.length - 1 - i : ℕ)) (d' := (s'.length - 1 - i : ℕ)) (A := B) (B := B) (by omega) (by omega) (by simp; grind) (by rfl)
        have h := h.trans this.symm
        symm
        apply h.symm.trans
        rfl
      ·
        omega
  else
    have h_neg : d < 0 := by omega
    have h_toNat := EqNegToNatNeg.of.Lt_0 h_neg
    if h_d : i ≥ (-d).toNat then
      apply SEq.of.SEqPermuteS.Eq.GtLength.GtLength.Ge h_d h_i h_i' h_eq
      rwa [h_toNat]
    else
      simp at h_d
      have := SEqPermuteS__Neg.of.Le (i := ⟨i, by grind⟩) (d := (-d).toNat) (by simp; omega) A
      rw [h_toNat] at this
      simp at this
      have h := h.symm.trans this
      have := SEqPermuteS__Neg.of.Le (i := ⟨i', by grind⟩) (d := (-d).toNat) (by simp; omega) B
      rw [h_toNat] at this
      simp at this
      have h := h.symm.trans this
      apply SEq.of.SEqPermuteS.Eq.GtLength.GtLength.Ge (d := i) _ (by omega) (by omega) h_eq
      ·
        have := SEqPermuteS.of.SEq.Eq.Eq.GtLength (i := i') (i' := i') (d' := -i') (d := -i) (A := B) (B := B) (by omega) (by omega) (by simp; omega) (by rfl)
        exact h.trans this.symm
      ·
        simp

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h_i : s.length > i)
  (h_i' : i' < s'.length)
  (h_eq : i = i')
  (h : A.permute ⟨i, h_i⟩ d ≃ B.permute ⟨i', h_i'⟩ d) :
-- imply
  A ≃ B := by
-- proof
  have h_length := Length.of.SEq.ndarray_shape h
  if h_d : d ≥ 0 then
    simp at h_length
    have h_toNat := EqToNat.of.Ge_0 h_d
    if h_d : i + d.toNat < s.length then
      apply SEq.of.SEqPermuteS.Eq.GtLength.GtLength.GtLength_Add.ndarray h_d h_i h_i' h_eq (h_toNat.symm ▸ h)
    else
      simp at h_d
      have h_A := SEqPermuteS.of.Add.ge.SubLength_1.ndarray (i := ⟨i, by grind⟩) (d := d.toNat) (by simp; omega) A
      rw [h_toNat] at h_A
      have h := h.symm.trans h_A
      have h_B := SEqPermuteS.of.Add.ge.SubLength_1.ndarray (i := ⟨i, by grind⟩) (d := d.toNat) (by simp; omega) B
      rw [h_toNat] at h_B
      have := SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray (i := i) (i' := i') (d := d) (d' := d) (A := B) (B := B) (by omega) (by omega) (by rfl) (by rfl)
      have h_B := this.symm.trans h_B
      have h := h.symm.trans h_B
      simp at h
      apply SEq.of.SEqPermuteS.Eq.GtLength.GtLength.GtLength_Add.ndarray (d := s.length - 1 - i) _ h_i h_i' h_eq
      ·
        have := SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray (i := i') (i' := i) (d := (s.length - 1 - i : ℕ)) (d' := (s'.length - 1 - i : ℕ)) (A := B) (B := B) (by omega) (by omega) (by simp; grind) (by rfl)
        have h := h.trans this.symm
        symm
        apply h.symm.trans
        rfl
      ·
        omega
  else
    have h_neg : d < 0 := by omega
    have h_toNat := EqNegToNatNeg.of.Lt_0 h_neg
    if h_d : i ≥ (-d).toNat then
      apply SEq.of.SEqPermuteS.Eq.GtLength.GtLength.Ge.ndarray h_d h_i h_i' h_eq
      rwa [h_toNat]
    else
      simp at h_d
      have := SEqPermuteS__Neg.of.Le.ndarray (i := ⟨i, by grind⟩) (d := (-d).toNat) (by simp; omega) A
      rw [h_toNat] at this
      simp at this
      have h := h.symm.trans this
      have := SEqPermuteS__Neg.of.Le.ndarray (i := ⟨i', by grind⟩) (d := (-d).toNat) (by simp; omega) B
      rw [h_toNat] at this
      simp at this
      have h := h.symm.trans this
      apply SEq.of.SEqPermuteS.Eq.GtLength.GtLength.Ge.ndarray (d := i) _ (by omega) (by omega) h_eq
      ·
        have := SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray (i := i') (i' := i') (d' := -i') (d := -i) (A := B) (B := B) (by omega) (by omega) (by simp; omega) (by rfl)
        exact h.trans this.symm
      ·
        simp


-- created on 2025-10-25
-- updated on 2026-12-24
