import Lemma.Random.IsVaR.Lt_1.Le0
import Lemma.Random.IsVaR_Fun_Add.IsVaR
open MeasureTheory Random


@[path]
private lemma main
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : ℝ}
-- given
  (h₀ : α ≥ 0)
  (h₁ : α < 1)
  (X : Ω → ℝ)
  (c : ℝ) :
-- imply
  finVaR μ (fun ω => X ω + c) α = finVaR μ X α + c := by
-- proof
  have h₂ := IsVaR.Lt_1.Le0 (μ := μ) (X := fun ω => X ω + c) h₀ h₁
  have h₃ := IsVaR_Fun_Add.IsVaR (IsVaR.Lt_1.Le0 (μ := μ) (X := X) h₀ h₁) c
  exact le_antisymm (h₃.isGreatest.2 h₂.isGreatest.1) (h₂.isGreatest.2 h₃.isGreatest.1)


-- created on 2026-09-26
-- updated on 2026-12-11
