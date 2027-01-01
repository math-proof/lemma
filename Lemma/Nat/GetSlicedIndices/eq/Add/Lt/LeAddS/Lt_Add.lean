import Lemma.Nat.GetSlicedIndices.eq.AddMul.Lt.Gt_0.LeAddMul.Lt_AddMul
import Lemma.Nat.EqLengthSlicedIndices.LeAddS.Lt_Add
open List Nat


private lemma lt_length
-- given
  (h_start : j < n + j)
  (h_stop : n + j ≤ n' + j)
  (h_i : i < (Nat.sliced_indices (step := 1) h_start h_stop (by simp)).length) :
-- imply
  (Nat.sliced_indices (step := 1) h_start h_stop (by simp))[i] = i + j := by
-- proof
  rw [EqLengthSlicedIndices.LeAddS.Lt_Add h_start h_stop] at h_i
  have h_start : j < n * 1 + j := by
    simp
    linarith
  have h_stop : n * 1 + j ≤ n' * 1 + j := by
    simp
    linarith
  have h_step : 1 > 0 := by
    simp
  have := GetSlicedIndices.eq.AddMul.Lt.Gt_0.LeAddMul.Lt_AddMul h_start h_stop h_step h_i
  simp at this
  simp [← this]
  congr
  ·
    grind
  ·
    grind
  ·
    grind
  ·
    rw [show n' * 1 = n' by simp]
  ·
    grind
  ·
    grind
  ·
    grind
  ·
    grind


@[path]
private lemma main
-- given
  (h_start : j < n + j)
  (h_stop : n + j ≤ n' + j)
  (h_i : i < n) :
-- imply
  have := EqLengthSlicedIndices.LeAddS.Lt_Add h_start h_stop
  (Nat.sliced_indices (step := 1) h_start h_stop (by simp))[i]'(by rwa [this]) = i + j := by
-- proof
  apply lt_length


-- created on 2025-05-24
-- updated on 2027-01-01
