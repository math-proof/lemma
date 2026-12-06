module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.Complex.Wiman.CumulantMoments
open MeasureTheory ProbabilityTheory Complex


/--
[contDiff_two_wimanGrowth](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Complex/Wiman/CumulantMoments.lean)
-/
@[path]
private lemma main
  {f : ℂ → ℂ}
-- given
  (hf : Differentiable ℂ f) :
-- imply
  ContDiff ℝ 2 (wimanGrowth f) := by
-- proof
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

/--
[deriv_wimanGrowth_eq_expectation](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Complex/Wiman/CumulantMoments.lean)
-/
@[path]
private lemma deriv_wimanGrowth_eq_expectation_eq
  {f : ℂ → ℂ}
  {x : ℝ}
-- given
  (hf : Differentiable ℂ f) :
-- imply
  deriv (wimanGrowth f) x =
    ∫ n : ℕ, (n : ℝ) ∂(wimanTiltedMeasure f x) := by
-- proof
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

/--
[iteratedDeriv_two_wimanGrowth_eq_variance](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Complex/Wiman/CumulantMoments.lean)
-/
@[path]
private lemma iteratedDeriv_two_wimanGrowth_eq_variance_eq
  {f : ℂ → ℂ}
  {x : ℝ}
-- given
  (hf : Differentiable ℂ f) :
-- imply
  iteratedDeriv 2 (wimanGrowth f) x =
    ProbabilityTheory.variance
    (fun n : ℕ => (n : ℝ)) (wimanTiltedMeasure f x) := by
-- proof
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

/--
[iteratedDeriv_two_wimanGrowth_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Complex/Wiman/CumulantMoments.lean)
-/
@[path]
private lemma iteratedDeriv_two_wimanGrowth_nonneg_eq
  {f : ℂ → ℂ}
  {x : ℝ}
-- given
  (hf : Differentiable ℂ f) :
-- imply
  0 ≤ iteratedDeriv 2 (wimanGrowth f) x := by
-- proof
  rw [iteratedDeriv_two_wimanGrowth_eq_variance_eq (f := f) (x := x) hf]
  exact ProbabilityTheory.variance_nonneg _ _


-- created on 2026-10-20
-- updated on 2026-12-06
