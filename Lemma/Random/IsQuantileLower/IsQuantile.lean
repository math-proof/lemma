import Class.Probability.Quantile
import Initialize.Tactic.Attr.Basic
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  {X : Ω → ℝ}
  {α q : ℝ}
-- given
  (h₀ : IsQuantile μ X α q) :
-- imply
  IsQuantileLower μ X α q :=
-- proof
  ⟨h₀.le_prob_ge⟩


-- created on 2026-09-26
-- updated on 2026-12-11
