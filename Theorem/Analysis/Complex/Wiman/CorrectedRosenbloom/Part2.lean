module
public import Lemma.Complex.Wiman.CorrectedRosenbloom


public section

open Complex


/-- Wiman majorant bounded by the maximum term and the growth variance. -/
theorem wimanMajorant_le_eight_mul_maximumTerm
  {f : ℂ → ℂ}
  {x : ℝ}
  (hf : Differentiable ℂ f) :
  wimanMajorant f (Real.exp x) ≤
    8 * wimanMaximumTerm f (Real.exp x) *
    (1 + Real.sqrt (iteratedDeriv 2 (wimanGrowth f) x)) :=
  _root_.Complex.Wiman.CorrectedRosenbloom (f := f) (x := x) hf


-- created on 2026-12-06
