import Lemma.Random.IsVaR.is.LeRealLtAndLt_RealLe
open MeasureTheory Random


@[path]
private lemma main
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {α v : ℝ}
  {f : ℝ → ℝ}
-- given
  (h₀ : StrictMono f)
  (h₁ : IsVaR μ X α v) :
-- imply
  IsVaR μ (f ∘ X) α (f v) := by
-- proof
  have e₁ : {ω | (f ∘ X) ω < f v} = {ω | X ω < v} := by
    ext
    simp [h₀.lt_iff_lt]
  have e₂ : {ω | (f ∘ X) ω ≤ f v} = {ω | X ω ≤ v} := by
    ext
    simp [h₀.le_iff_le]
  rw [IsVaR.is.LeRealLtAndLt_RealLe, e₁, e₂]
  exact IsVaR.is.LeRealLtAndLt_RealLe.mp h₁


-- created on 2026-09-26
-- updated on 2026-12-11
