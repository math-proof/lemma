import Syntax.Term.Prob_Brace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Conditional
import Def.Probability.SymbolicProbability
import Syntax.Probability.Probability.LiftRV
import Def.Probability.JointRv
import Def.Macro.MacroMTerm.ArraySyntax
import Syntax.Term.Prob_Joint
import Syntax.Term.Prob_CondJointS
import Syntax.Term.Prob_Cond_AndEqS
import Syntax.Term.Prob_AndEqS
import Syntax.Term.Prob_CondAndSEqS
import Syntax.Term.Prob_CondAndEqS
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  [ReferenceMeasure α]
  {π : Measure Ω} {x y : Ω → α} [SinglePSpace π x] [SinglePSpace π y]
-- given
  (h : x =ᵐ[π] y) :
-- imply
  ∀ a, ℙ[π](x = a) = ℙ[π](y = a) := by
-- proof
  intro a
  unfold Measure.prob
  rw [Measure.map_congr h]


-- created on 2020-12-13
-- updated on 2026-12-24
