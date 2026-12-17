import Initialize.Tactic.Attr.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Notation.Analysis.Real.Numbers
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace α]
  {μ : Measure α}
  {f g : α → ℝ₊}
-- given
  (h : ∀ x : α, f x = g x) :
-- imply
  ∫⁻ x, f x ∂μ = ∫⁻ x, g x ∂μ :=
-- proof
  lintegral_congr_ae (ae_of_all μ h)


-- created on 2026-09-14
-- updated on 2026-12-17
