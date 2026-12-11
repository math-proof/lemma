import Lemma.Random.IsCofinalForQuantileLower.Lt_1.Le0
open MeasureTheory Random


@[path]
private lemma main
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {α v : ℝ}
-- given
  (h₀ : α ≥ 0)
  (h₁ : α < 1) :
-- imply
  IsVaRQuantile μ X α v ↔ IsVaR μ X α v := by
-- proof
  constructor
  ·
    intro h
    exact ⟨⟨(⟨h.isGreatest.1.le_prob_ge⟩ : IsQuantileLower μ X α v), upperBounds_mono_of_isCofinalFor (IsCofinalForQuantileLower.Lt_1.Le0 h₀ h₁ X) h.isGreatest.2⟩⟩
  ·
    intro h
    exact ⟨⟨IsQuantile.IsVaR h, upperBounds_mono_of_isCofinalFor (fun q hq => ⟨q, (⟨hq.le_prob_ge⟩ : IsQuantileLower μ X α q), le_rfl⟩) h.isGreatest.2⟩⟩


-- created on 2026-09-26
-- updated on 2026-12-11
