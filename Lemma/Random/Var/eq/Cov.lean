import Mathlib.Probability.Independence.Integration
import Lemma.Random.Var.eq.Integral
import Lemma.Random.Cov.eq.Integral
import Initialize.Tactic.Attr.Basic
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  {π : Measure Ω}
  {x : Ω → ℝ}
-- given
  [PSpace π x] :
-- imply
  Var π x = Cov π x x := by
-- proof
  rw [Random.Var.eq.Integral, Random.Cov.eq.Integral]
  simp only [sq]


-- created on 2023-04-14
-- updated on 2026-12-11
