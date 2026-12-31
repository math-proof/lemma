import Lemma.Int.AbsNeg.eq.Abs
import Lemma.Int.SubNeg_Neg.eq.NegSub
import Lemma.Hyperreal.Gt_0.Gt_0.InfinitesimalDivAbs_AddAddAbsS_1
open Hyperreal Int Nat


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : a → ∞)
  (h_b : b → ∞)
  (h : (|a - b| / (|a| + |b| + 1)) → 0) :
-- imply
  0 < a * b := by
-- proof
  if h_a_0 : a > 0 then
    apply Lt0Mul.of.Gt_0.Gt_0 h_a_0
    apply Gt_0.Gt_0.InfinitesimalDivAbs_AddAddAbsS_1 h_a h_b h h_a_0
  else if h_a_0 : a < 0 then
    apply Lt0Mul.Lt_0.Lt_0 h_a_0
    have h_a_0 := GtNeg_0.Lt_0 h_a_0
    have h_a := InfiniteNeg.of.Infinite h_a
    have h_b := InfiniteNeg.of.Infinite h_b
    have h : (|-a - -b| / (|-a| + |-b| + 1)) → 0 := by
      rw [SubNeg_Neg.eq.NegSub]
      repeat rw [AbsNeg.eq.Abs]
      assumption
    have h_b_0 := Gt_0.Gt_0.InfinitesimalDivAbs_AddAddAbsS_1 h_a h_b h h_a_0
    simp at h_b_0
    assumption
  else
    have : a = 0 := by linarith
    have h_a_ne_0 := Ne_0.Infinite h_a
    contradiction


-- created on 2025-12-22
-- updated on 2027-01-01
