import Class.Probability.Decision.Risk.ValueAtRisk
import Initialize.Tactic.Attr.Basic
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  {X : Ω → ℝ}
  {α v : ℝ}
-- given
  (h₀ : IsVaRQuantile μ X α v) :
-- imply
  IsQuantileLower μ X α v :=
-- proof
  ⟨h₀.isGreatest.1.le_prob_ge⟩


-- created on 2026-09-26
-- updated on 2026-12-11
