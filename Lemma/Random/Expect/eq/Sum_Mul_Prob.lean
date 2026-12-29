import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.WithDensity
import Syntax.Term.Var
import Syntax.Term.Expect_Cond_AndEqS
import Syntax.Term.Expect_Cond_Joint
import Syntax.Term.Expect_Cond_Eq
import Lemma.Random.Map.eq.WithDensityProb
import Theorem.Probability.JointRv.AsRV
import Theorem.Probability.SymbolicProbability
import Initialize.Tactic.Attr.Basic
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  [μ : ReferenceMeasure α]
  [Countable α]
  [MeasurableSingletonClass α]
  {π : Measure Ω} {a : Ω → α} {f : α → ENNReal}
-- given
  (hP : SinglePSpace π a)
  (hf : Measurable f)
  (hμ : μ.measure = Measure.count) :
-- imply
  𝔼[a: π](f a) = ∑' «\sf{a}» : α, f «\sf{a}» * ℙ[π](a = «\sf{a}») := by
-- proof
  simp only [Expectation.asRV_function, Expectation.ofRV, expectation_ennreal]
  have hmp : Measurable (π.prob a) :=
    Measure.measurable_rnDeriv (π.map a) ReferenceMeasure.measure
  rw [Random.Map.eq.WithDensityProb,
    lintegral_withDensity_eq_lintegral_mul _ hmp hf, hμ, lintegral_count]
  exact tsum_congr fun _ => mul_comm _ _


-- created on 2023-03-20
-- updated on 2026-11-17
