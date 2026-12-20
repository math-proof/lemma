import Lemma.List.EqPermutePermute__Neg.of.In_Ioo_Length
import Lemma.List.Permute__Neg.eq.Rotate_SubLength_1.of.GtLength_0
import Lemma.Nat.ToNatSub_Neg.eq.Add1
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.PermuteHeadCast.as.PermuteHead.of.Eq
import Lemma.Tensor.SEqPermute
import Lemma.Tensor.SEqPermuteHeadPermuteTail.of.Ne_Nil
open Bool List Nat Tensor


@[path]
private lemma main
  [NeZero d]
  {s : List ℕ}
-- given
  (h : d = s.length - 1)
  (X : Tensor α s) :
-- imply
  have h_d := NeZero.pos d
  (X.permute ⟨d, by omega⟩ (-d)).permute ⟨0, by simp; omega⟩ d ≃ X := by
-- proof
  intro h_d
  rw [@Tensor.Permute.eq.Ite (i := ⟨0, by simp; omega⟩) (d := d)]
  simp
  have h_permute := EqPermutePermute__Neg.of.In_Ioo_Length (s := s) (i := d) (j := 0) ⟨by omega, by omega⟩
  simp at h_permute
  split_ifs with h_d
  ·
    subst h_d
    apply SEqCast.of.SEq.Eq
    ·
      rw [h_permute]
      simp [EqPermute]
    ·
      apply SEqPermute
  ·
    apply SEqCast.of.SEq.Eq
    ·
      simp [Permute.eq.Append_AppendRotateTakeDrop]
    ·
      subst h
      rw [EqAddSub.of.Ge (by omega)]
      rw [@Tensor.Permute.eq.Ite]
      simp
      split_ifs with h_gt_1
      ·
        omega
      ·
        have h_toNat := ToNatSub_Neg.eq.Add1 (s.length - 1)
        rw [EqAdd_Sub.of.Ge (by omega)] at h_toNat
        rw [PermuteHeadCast.eq.Cast_PermuteHead.of.Eq]
        ·
          apply SEqCast.of.SEq.Eq
          ·
            rw [h_toNat]
            simp
            repeat rw [Drop.eq.Nil.of.LeLength (by simp)]
            simp
            repeat rw [EqTake.of.LeLength (by simp)]
            rw [Permute__Neg.eq.Rotate_SubLength_1.of.GtLength_0]
            omega
          ·
            rw [h_toNat]
            apply SEqPermuteHeadPermuteTail.of.Ne_Nil
            aesop
        ·
          rw [h_toNat]
          simp
          rw [Permute__Neg.eq.Rotate_SubLength_1.of.GtLength_0]
          omega

@[path]
private lemma ndarray
  [NeZero d]
  {s : List ℕ}
-- given
  (h : d = s.length - 1)
  (X : NDArray α s) :
-- imply
  have h_d := NeZero.pos d
  (X.permute ⟨d, by omega⟩ (-d)).permute ⟨0, by simp; omega⟩ d ≃ X := by
-- proof
  intro h_d
  rw [@Tensor.Permute.eq.Ite.ndarray (i := ⟨0, by simp; omega⟩) (d := d)]
  simp
  have h_permute := EqPermutePermute__Neg.of.In_Ioo_Length (s := s) (i := d) (j := 0) ⟨by omega, by omega⟩
  simp at h_permute
  split_ifs with h_d
  ·
    subst h_d
    apply SEqCast.of.SEq.Eq
    ·
      rw [h_permute]
      simp [EqPermute]
    ·
      apply SEqPermute.ndarray
  ·
    apply SEqCast.of.SEq.Eq
    ·
      simp [Permute.eq.Append_AppendRotateTakeDrop]
    ·
      subst h
      rw [EqAddSub.of.Ge (by omega)]
      rw [@Tensor.Permute.eq.Ite.ndarray]
      simp
      split_ifs with h_gt_1
      ·
        omega
      ·
        have h_toNat := ToNatSub_Neg.eq.Add1 (s.length - 1)
        rw [EqAdd_Sub.of.Ge (by omega)] at h_toNat
        rw [PermuteHeadCast.eq.Cast_PermuteHead.of.Eq.ndarray]
        ·
          apply SEqCast.of.SEq.Eq
          ·
            rw [h_toNat]
            simp
            repeat rw [Drop.eq.Nil.of.LeLength (by simp)]
            simp
            repeat rw [EqTake.of.LeLength (by simp)]
            rw [Permute__Neg.eq.Rotate_SubLength_1.of.GtLength_0]
            omega
          ·
            rw [h_toNat]
            apply SEqPermuteHeadPermuteTail.of.Ne_Nil.ndarray
            aesop
        ·
          rw [h_toNat]
          simp
          rw [Permute__Neg.eq.Rotate_SubLength_1.of.GtLength_0]
          omega


-- created on 2025-10-26
-- updated on 2026-12-21
