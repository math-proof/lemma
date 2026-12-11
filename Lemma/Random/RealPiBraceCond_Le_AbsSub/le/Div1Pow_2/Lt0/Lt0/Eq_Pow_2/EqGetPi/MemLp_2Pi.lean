import Mathlib.Probability.Moments.Variance
import Notation.Algebra.Power
import Lemma.Random.Var.eq.Integral
open MeasureTheory ProbabilityTheory Random


@[path]
private lemma main
  [MeasurableSpace Ω]
  {x : Ω → ℝ}
  {π : Measure Ω} [PSpace π x]
  {μ σ k : ℝ}
-- given
  (h₀ : MemLp x 2 π)
  (h₁ : π[x] = μ)
  (h₂ : Var π x = σ²)
  (h₃ : k > 0)
  (h₄ : σ > 0) :
-- imply
  π.real {ω | k * σ ≤ |x ω - μ|} ≤ 1 / k² := by
-- proof
  have hV : variance x π = σ² := by
    rw [variance_eq_integral (PSpace.aemeasurable (x := x)), ← Var.eq.Integral, h₂]
  have hdiv : σ² / (k * σ)² = 1 / k² := by
    field_simp [h₃.ne', h₄.ne']
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  simpa [measureReal_def, hV, h₁, hdiv] using meas_ge_le_variance_div_sq (μ := π) h₀ (mul_pos h₃ h₄)


-- created on 2023-04-18
-- updated on 2026-12-11
