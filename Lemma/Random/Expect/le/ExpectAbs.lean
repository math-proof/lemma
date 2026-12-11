import Lemma.Int.GeAbs
import Lemma.Random.LeIntegralS.Integrable.Integrable.All_Le
import Initialize.Tactic.Attr.Basic
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  {f : Ω → ℝ}
-- given
  (h : Integrable f μ) :
-- imply
  ∫ ω, f ω ∂μ ≤ ∫ ω, |f ω| ∂μ := by
-- proof
  have h₁ : ∀ ω, f ω ≤ |f ω| := fun ω => Int.GeAbs (f ω)
  exact Random.LeIntegralS.Integrable.Integrable.All_Le h₁ h h.abs


-- created on 2023-04-15
-- updated on 2026-11-17
