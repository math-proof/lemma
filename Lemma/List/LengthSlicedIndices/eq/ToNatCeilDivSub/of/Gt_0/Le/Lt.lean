module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Theorem.Rat.LtDivS.of.Lt.Gt_0
public import Lemma.Int.GeCeil
public import Lemma.Nat.LeMulS.of.Le.Gt_0
public import Lemma.Rat.EqMulDiv.of.Gt_0
public import Lemma.Nat.Sub.gt.Zero.is.Gt
public import Lemma.Nat.CoeSub.eq.SubCoeS.of.Gt
public import Lemma.Nat.Gt.of.Ge.Gt
public import Lemma.Int.LtCoeS.is.Lt
public import Lemma.Int.EqToNat.of.Gt_0
public import Lemma.List.LengthSlicedIndices.eq.CeilDivSub.of.Gt_0.Le.Lt.Sub.le.Mul
public import Lemma.Nat.Coe.is.Eq
open List Int Nat Rat
public section


@[path]
private lemma main
-- given
  (h_start : start < stop)
  (h_stop : stop ≤ n)
  (h_step : step > 0) :
-- imply
  (Nat.sliced_indices h_start h_stop h_step).length = ⌈(stop - start : ℚ) / step⌉.toNat := by
-- proof
  have h_pos := Sub.gt.Zero.of.Gt h_start
  have h_pos := GtCoeS.of.Gt (R := ℚ) h_pos
  rw [CoeSub.eq.SubCoeS.of.Gt h_start] at h_pos
  have h_step' := GtCoeS.of.Gt (R := ℚ) h_step
  have h_pos := GtDivS.of.Gt.Gt_0 h_pos h_step'
  simp at h_pos
  have h_Le := GeCeil (x := (stop - start : ℚ) / step)
  have h_pos := Gt.of.Ge.Gt h_Le h_pos
  have h_pos := Gt.of.GtCoeS h_pos
  have h_Eq := EqToNat.of.Gt_0 h_pos
  apply Eq.of.Coe (R := ℤ)
  rw [h_Eq]
  have h_Le := LeMulS.of.Le.Gt_0 h_Le h_step'
  rw [EqMulDiv.of.Gt_0 h_step'] at h_Le
  rw [← h_Eq] at h_Le
  rw [SubCoeS.eq.CoeSub.of.Gt h_start] at h_Le
  apply LengthSlicedIndices.eq.CeilDivSub.of.Gt_0.Le.Lt.Sub.le.Mul (by norm_cast at ⊢ h_Le) h_start h_stop h_step


-- created on 2025-05-04
-- updated on 2026-11-30
