import Lemma.Random.IsQuantileLower_Circ.IsQuantileLower.Monotone
import Def.Probability.Quantile
open MeasureTheory Random


@[path]
private lemma main
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : Ω → ℝ}
  {f : ℝ → ℝ}
-- given
  (h₀ : Monotone f)
  (α : ℝ) :
-- imply
  f '' quantileLower μ X α ⊆ quantileLower μ (f ∘ X) α := by
-- proof
  rintro _ ⟨q, hq, rfl⟩
  exact IsQuantileLower_Circ.IsQuantileLower.Monotone h₀ hq


-- created on 2026-09-26
-- updated on 2026-12-11
