module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.Complex.Wiman.CumulantMoments


@[expose] public section

open MeasureTheory ProbabilityTheory Complex


/-- The Wiman growth function is twice continuously differentiable over ℝ. -/
theorem contDiff_two_wimanGrowth
  {f : ℂ → ℂ}
  (hf : Differentiable ℂ f) :
  ContDiff ℝ 2 (wimanGrowth f) := by
  have hcgf :
    ProbabilityTheory.cgf (fun n : ℕ => (n : ℝ))
      (wimanCoefficientMeasure f) = wimanGrowth f := by
    funext x
    exact _root_.Complex.Wiman.CoefficientExponentialFamily.wiman_cgf_eq_growth (f := f) (x := x) hf
  rw [← hcgf]
  have hAnalytic :
    AnalyticOnNhd ℝ
      (ProbabilityTheory.cgf (fun n : ℕ => (n : ℝ))
        (wimanCoefficientMeasure f)) Set.univ := by
    simpa [_root_.Complex.Wiman.CoefficientExponentialFamily.integrableExpSet_wimanCoefficientMeasure_eq_univ (f := f) hf] using
      (ProbabilityTheory.analyticOnNhd_cgf
        (X := fun n : ℕ => (n : ℝ)) (μ := wimanCoefficientMeasure f))
  exact hAnalytic.contDiff

/-- The derivative of the Wiman growth is the first moment under the tilted measure. -/
theorem deriv_wimanGrowth_eq_expectation
  {f : ℂ → ℂ}
  {x : ℝ}
  (hf : Differentiable ℂ f)
  (_hne : ∃ n, wimanTaylorCoefficient f n ≠ 0) :
  deriv (wimanGrowth f) x =
    ∫ n : ℕ, (n : ℝ) ∂(wimanTiltedMeasure f x) := by
  have hcgf :
    ProbabilityTheory.cgf (fun n : ℕ => (n : ℝ))
      (wimanCoefficientMeasure f) = wimanGrowth f := by
    funext y
    exact _root_.Complex.Wiman.CoefficientExponentialFamily.wiman_cgf_eq_growth (f := f) (x := y) hf
  rw [← hcgf]
  simpa only [wimanTiltedMeasure] using
    (ProbabilityTheory.integral_tilted_mul_self
      (X := fun n : ℕ => (n : ℝ)) (μ := wimanCoefficientMeasure f) (t := x)
      (_root_.Complex.Wiman.CoefficientExponentialFamily.mem_interior_integrableExpSet_wimanCoefficientMeasure (f := f) (x := x) hf)).symm

/-- The second iterated derivative of the Wiman growth is the tilted variance. -/
theorem iteratedDeriv_two_wimanGrowth_eq_variance
  {f : ℂ → ℂ}
  {x : ℝ}
  (hf : Differentiable ℂ f)
  (_hne : ∃ n, wimanTaylorCoefficient f n ≠ 0) :
  iteratedDeriv 2 (wimanGrowth f) x =
    ProbabilityTheory.variance
    (fun n : ℕ => (n : ℝ)) (wimanTiltedMeasure f x) := by
  have hcgf :
    ProbabilityTheory.cgf (fun n : ℕ => (n : ℝ))
      (wimanCoefficientMeasure f) = wimanGrowth f := by
    funext y
    exact _root_.Complex.Wiman.CoefficientExponentialFamily.wiman_cgf_eq_growth (f := f) (x := y) hf
  rw [← hcgf]
  simpa only [wimanTiltedMeasure] using
    (ProbabilityTheory.variance_tilted_mul
      (X := fun n : ℕ => (n : ℝ)) (μ := wimanCoefficientMeasure f) (t := x)
      (_root_.Complex.Wiman.CoefficientExponentialFamily.mem_interior_integrableExpSet_wimanCoefficientMeasure (f := f) (x := x) hf)).symm

/-- The second iterated derivative of the Wiman growth is nonnegative. -/
theorem iteratedDeriv_two_wimanGrowth_nonneg
  {f : ℂ → ℂ}
  {x : ℝ}
  (hf : Differentiable ℂ f)
  (hne : ∃ n, wimanTaylorCoefficient f n ≠ 0) :
  0 ≤ iteratedDeriv 2 (wimanGrowth f) x := by
  rw [iteratedDeriv_two_wimanGrowth_eq_variance (f := f) (x := x) hf hne]
  exact ProbabilityTheory.variance_nonneg _ _


-- created on 2026-12-06
