import Lemma.Random.EqFinVaR_Circ.StrictMono.Lt_1.Le0
open MeasureTheory Random


@[path]
private lemma main
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α c : ℝ}
-- given
  (h₀ : α ≥ 0)
  (h₁ : α < 1)
  (h₂ : c > 0)
  (X : Ω → ℝ) :
-- imply
  finVaR μ (fun ω => c * X ω) α = c * finVaR μ X α :=
-- proof
  EqFinVaR_Circ.StrictMono.Lt_1.Le0 (f := (c * ·)) h₀ h₁ (fun _ _ h => mul_lt_mul_of_pos_left h h₂) X


-- created on 2026-09-26
-- updated on 2026-12-11
