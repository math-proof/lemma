import Lemma.Random.EqFinVaR_Circ.StrictMono.Lt_1.Le0
import Initialize.Tactic.Attr.Basic
open MeasureTheory


@[path]
private lemma main
  {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α c : ℝ}
-- given
  (h₀ : 0 ≤ α)
  (h₁ : α < 1)
  (h₂ : 0 < c)
  (X : Ω → ℝ) :
-- imply
  finVaR μ (fun ω => c * X ω) α = c * finVaR μ X α := by
-- proof
  exact Random.EqFinVaR_Circ.StrictMono.Lt_1.Le0 (f := (c * ·)) h₀ h₁ (fun _ _ h => mul_lt_mul_of_pos_left h h₂) X


-- created on 2026-09-26
-- updated on 2026-11-17
