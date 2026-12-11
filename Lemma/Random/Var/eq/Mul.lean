import Mathlib.Probability.Independence.Integration
import Lemma.Random.Var.eq.Integral
import Initialize.Tactic.Attr.Basic
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  {π : Measure Ω}
  {x : Ω → ℝ}
  {c : ℝ}
-- given
  [PSpace π x]
  [PSpace π (fun ω => c * x ω)] :
-- imply
  Var π (fun ω => c * x ω) = c ^ 2 * Var π x := by
-- proof
  have e : ∀ ω, (c * x ω - c * ∫ ω', x ω' ∂π) ^ 2 = c ^ 2 * (x ω - ∫ ω', x ω' ∂π) ^ 2 := fun ω => by ring
  simp only [Random.Var.eq.Integral, integral_const_mul, e]


-- created on 2023-04-19
-- updated on 2026-12-11
