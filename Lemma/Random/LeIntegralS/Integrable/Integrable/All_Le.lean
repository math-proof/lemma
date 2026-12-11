import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Initialize.Tactic.Attr.Basic
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  {f g : Ω → ℝ}
-- given
  (h₀ : ∀ ω, f ω ≤ g ω)
  (h₁ : Integrable f μ)
  (h₂ : Integrable g μ) :
-- imply
  ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ :=
-- proof
  integral_mono h₁ h₂ h₀


-- created on 2023-04-04
-- updated on 2026-12-11
