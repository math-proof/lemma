import Class.Probability.Decision.Risk.ValueAtRisk
import Lemma.Random.IsCofinalFor_QuantileLower.Le
open MeasureTheory Random


@[path]
private lemma main
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]
  {X Y : Ω → ℝ}
  {α v₁ v₂ : ℝ}
-- given
  (h₀ : X ≤ Y)
  (h₁ : IsVaR μ X α v₁)
  (h₂ : IsVaR μ Y α v₂) :
-- imply
  v₁ ≤ v₂ :=
-- proof
  upperBounds_mono_of_isCofinalFor (IsCofinalFor_QuantileLower.Le h₀ α) h₂.isGreatest.2 h₁.isGreatest.1


-- created on 2026-09-26
-- updated on 2026-12-11
