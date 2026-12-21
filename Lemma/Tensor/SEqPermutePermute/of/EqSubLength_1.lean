import Lemma.List.EqPermutePermute.of.In_Ioo_Length
import Lemma.List.EqRotatePermute.of.GtLength_0
import Lemma.Nat.ToNatSub_Neg.eq.Add1
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.PermuteTailCast.as.PermuteTail.of.Eq
import Lemma.Tensor.SEqPermuteTailPermuteHead
open Bool Tensor Nat List


@[path]
private lemma main
  [NeZero d]
  {s : List ℕ}
-- given
  (h : d = s.length - 1)
  (X : Tensor α s) :
-- imply
  have := NeZero.pos d
  (X.permute ⟨0, by omega⟩ d).permute ⟨d, by simp; omega⟩ (-d) ≃ X := by
-- proof
  intro h_d
  rw [@Tensor.Permute.eq.Ite (i := ⟨d, by simp; omega⟩) (d := -d)]
  simp
  split_ifs with h_sub h_neg
  repeat omega
  have h_permute := EqPermutePermute.of.In_Ioo_Length (s := s) (i := 0) (j := s.length - 1) ⟨by omega, by omega⟩
  simp at h_permute
  apply SEqCast.of.SEq.Eq
  ·
    simp [Cast.eq.OfNat (α := ℤ) 1 ▸ ToNatAdd.eq.Add 1 d]
    subst h
    rw [EqAdd_Sub.of.Ge (by omega)]
    simp
    rw [h_permute]
    apply EqRotatePermute.of.GtLength_0
  ·
    have h_toNat := ToNatSub_Neg.eq.Add1 d
    rw [h_toNat]
    subst h
    rw [EqAdd_Sub.of.Ge (by omega)]
    rw [@Tensor.Permute.eq.Ite]
    simp
    split_ifs with h_gt_1 h_eq_0
    ·
      have h_cancel := EqAddSub.of.Ge (a := 1) (b := s.length) (by omega)
      rw [PermuteTailCast.eq.Cast_PermuteTail.of.Eq]
      ·
        apply SEqCast.of.SEq.Eq
        ·
          simp [h_cancel]
          simp [Permute.eq.Rotate.of.GtLength_0]
        ·
          rw [h_cancel]
          apply SEqPermuteTailPermuteHead
      ·
        simp [h_cancel]
        simp [Permute.eq.Rotate.of.GtLength_0]
    ·
      omega
    ·
      omega

@[path]
private lemma ndarray
  [NeZero d]
  {s : List ℕ}
-- given
  (h : d = s.length - 1)
  (X : NDArray α s) :
-- imply
  have := NeZero.pos d
  (X.permute ⟨0, by omega⟩ d).permute ⟨d, by simp; omega⟩ (-d) ≃ X := by
-- proof
  intro h_d
  rw [Tensor.Permute.eq.Ite.ndarray (X.permute ⟨0, by omega⟩ d) ⟨d, by simp; omega⟩ (-d)]
  simp
  split_ifs with h_sub h_neg
  repeat omega
  have h_permute := EqPermutePermute.of.In_Ioo_Length (s := s) (i := 0) (j := s.length - 1) ⟨by omega, by omega⟩
  simp at h_permute
  apply SEqCast.of.SEq.Eq
  ·
    simp [Cast.eq.OfNat (α := ℤ) 1 ▸ ToNatAdd.eq.Add 1 d]
    subst h
    rw [EqAdd_Sub.of.Ge (by omega)]
    simp
    rw [h_permute]
    apply EqRotatePermute.of.GtLength_0
  ·
    have h_toNat := ToNatSub_Neg.eq.Add1 d
    rw [h_toNat]
    subst h
    rw [EqAdd_Sub.of.Ge (by omega)]
    rw [@Tensor.Permute.eq.Ite.ndarray]
    simp
    split_ifs with h_gt_1 h_eq_0
    ·
      have h_cancel := EqAddSub.of.Ge (a := 1) (b := s.length) (by omega)
      rw [PermuteTailCast.eq.Cast_PermuteTail.of.Eq.ndarray]
      ·
        apply SEqCast.of.SEq.Eq
        ·
          simp [h_cancel]
          simp [Permute.eq.Rotate.of.GtLength_0]
        ·
          rw [h_cancel]
          apply SEqPermuteTailPermuteHead.ndarray
      ·
        simp [h_cancel]
        simp [Permute.eq.Rotate.of.GtLength_0]
    ·
      omega
    ·
      omega


-- created on 2025-10-19
-- updated on 2026-12-21
