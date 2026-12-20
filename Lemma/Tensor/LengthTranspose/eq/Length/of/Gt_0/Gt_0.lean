import Lemma.List.Permute.of.Eq.Val.Eq
import Lemma.List.EqSwap.of.OrLeSLength
import Lemma.Tensor.LengthCast.eq.Length.of.Eq
import Lemma.Tensor.LengthPermute.eq.Length.of.Ge_0.GtVal_0
import Lemma.Tensor.LengthPermute.eq.Length.of.Lt0Add.GtVal_0
open List Tensor


@[path]
private lemma main
-- given
  (h_i : i > 0)
  (h_j : j > 0)
  (X : Tensor α s) :
-- imply
  (X.transpose i j).length = X.length := by
-- proof
  unfold Tensor.transpose
  simp
  split_ifs with h_eq h_ge h_gt
  ·
    rw [LengthCast.eq.Length.of.Eq]
    subst h_eq
    simp
  ·
    rw [LengthCast.eq.Length.of.Eq]
    rwa [EqSwap.of.OrLeSLength]
  ·
    rw [LengthCast.eq.Length.of.Eq]
    ·
      rw [LengthPermute.eq.Length.of.Lt0Add.GtVal_0]
      ·
        rw [LengthPermute.eq.Length.of.Ge_0.GtVal_0]
        ·
          simp [h_gt, h_j]
        ·
          simp [h_gt]
          grind
      ·
        simp [h_gt, h_i]
      ·
        simp [h_gt]
        grind
    ·
      simp [h_gt]
      rw [Swap]
      rw [Swap.eq.PermutePermute.of.Lt.GtLength]
      ·
        repeat rw [Permute.of.Eq.Val.Eq]
        ·
          rfl
        ·
          simp [h_gt]
        ·
          simp [h_gt]
        ·
          rfl
        ·
          rfl
      ·
        aesop
      ·
        grind
  ·
    rw [LengthCast.eq.Length.of.Eq]
    ·
      rw [LengthPermute.eq.Length.of.Lt0Add.GtVal_0]
      ·
        rw [LengthPermute.eq.Length.of.Ge_0.GtVal_0]
        ·
          simpa [h_gt]
        ·
          simp [h_gt]
          grind
      ·
        simpa [h_gt]
      ·
        simp [h_gt]
        grind
    ·
      simp [h_gt]
      rw [Swap.eq.PermutePermute.of.Lt.GtLength]
      ·
        repeat rw [Permute.of.Eq.Val.Eq]
        ·
          rfl
        ·
          simp [h_gt]
        ·
          simp [h_gt]
        ·
          rfl
        ·
          rfl
      ·
        aesop
      ·
        grind

@[path]
private lemma ndarray
-- given
  (h_i : i > 0)
  (h_j : j > 0)
  (X : NDArray α s) :
-- imply
  (X.transpose i j).length = X.length := by
-- proof
  unfold NDArray.transpose
  simp
  split_ifs with h_eq h_ge h_gt
  ·
    rw [LengthCast.eq.Length.of.Eq.ndarray]
    subst h_eq
    simp
  ·
    rw [LengthCast.eq.Length.of.Eq.ndarray]
    rwa [EqSwap.of.OrLeSLength]
  ·
    rw [LengthCast.eq.Length.of.Eq.ndarray]
    ·
      rw [LengthPermute.eq.Length.of.Lt0Add.GtVal_0.ndarray]
      ·
        rw [LengthPermute.eq.Length.of.Ge_0.GtVal_0.ndarray]
        ·
          simp [h_gt, h_j]
        ·
          simp [h_gt]
          grind
      ·
        simp [h_gt, h_i]
      ·
        simp [h_gt]
        grind
    ·
      simp [h_gt]
      rw [Swap]
      rw [Swap.eq.PermutePermute.of.Lt.GtLength]
      ·
        repeat rw [Permute.of.Eq.Val.Eq]
        ·
          rfl
        ·
          simp [h_gt]
        ·
          simp [h_gt]
        ·
          rfl
        ·
          rfl
      ·
        aesop
      ·
        grind
  ·
    rw [LengthCast.eq.Length.of.Eq.ndarray]
    ·
      rw [LengthPermute.eq.Length.of.Lt0Add.GtVal_0.ndarray]
      ·
        rw [LengthPermute.eq.Length.of.Ge_0.GtVal_0.ndarray]
        ·
          simpa [h_gt]
        ·
          simp [h_gt]
          grind
      ·
        simpa [h_gt]
      ·
        simp [h_gt]
        grind
    ·
      simp [h_gt]
      rw [Swap.eq.PermutePermute.of.Lt.GtLength]
      ·
        repeat rw [Permute.of.Eq.Val.Eq]
        ·
          rfl
        ·
          simp [h_gt]
        ·
          simp [h_gt]
        ·
          rfl
        ·
          rfl
      ·
        aesop
      ·
        grind


-- created on 2026-07-03
-- updated on 2026-12-20
