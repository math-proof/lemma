import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.WithDensity
import Syntax.Term.Var
import Syntax.Term.Expect_Cond_AndEqS
import Syntax.Term.Expect_Cond_Joint
import Syntax.Term.Expect_Cond_Eq
import Initialize.Tactic.Attr.Basic
import Theorem.Probability.JointRv.AsRV
import Theorem.Probability.SymbolicProbability
open MeasureTheory


@[path, comm]
private lemma main
  [MeasurableSpace Ω]
  [ReferenceMeasure α]
  {π : Measure Ω}
  {a : Ω → α}
  {f : α → ENNReal}
-- given
  (hP : SinglePSpace π a)
  (hf : Measurable f)
  (c : ENNReal) :
-- imply
  𝔼[a: π](c * f a) = c * 𝔼[a: π](f a) := by
-- proof
  simp only [Expectation.asRV_function, Expectation.ofRV, expectation_ennreal]
  exact lintegral_const_mul c hf


-- created on 2023-03-24
-- updated on 2026-11-16
