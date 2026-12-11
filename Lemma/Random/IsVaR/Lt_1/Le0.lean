import Lemma.Random.LeReal_BraceCond_Lt_FinVaR.et.Lt_Real_BraceCond_Le_FinVaR.Lt_1.Le0
import Lemma.Random.IsVaR.is.LeRealLtAndLt_RealLe
open MeasureTheory Random


@[path]
private lemma main
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {α : ℝ}
-- given
  (h₀ : α ≥ 0)
  (h₁ : α < 1) :
-- imply
  IsVaR μ X α (finVaR μ X α) :=
-- proof
  IsVaR.is.LeRealLtAndLt_RealLe.mpr (LeReal_BraceCond_Lt_FinVaR.et.Lt_Real_BraceCond_Le_FinVaR.Lt_1.Le0 h₀ h₁)


-- created on 2026-09-26
-- updated on 2026-12-11
