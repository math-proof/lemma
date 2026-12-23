import Mathlib.Probability.Independence.Integration
import Syntax.Order.Sup
import Def.Probability.Moments.Variance
import Theorem.Probability.SymbolicProbability
import Initialize.Tactic.Attr.Basic
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  [MeasurableSpace α]
  {π : Measure Ω}
  {x : Ω → α}
  {f : α → ℝ}
-- given
  [PSpace π x]
  (hb : sup[a] f a < ∞)
  (hf : Integrable f (π.map x)) :
-- imply
  𝔼[x: π](f x) ≤ ⨆ a, f a := by
-- proof
  have : IsProbabilityMeasure (π.map x) := inferInstance
  simp only [Expectation.asRV_function, Expectation.ofRV, expectation_real]
  calc _ ≤ ∫ _, (⨆ a, f a) ∂(π.map x) := integral_mono hf (integrable_const _) (fun a => le_ciSup hb a)
    _ = ⨆ a, f a := by simp


-- created on 2023-04-04
-- updated on 2026-12-23
