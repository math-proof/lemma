import Syntax.Term.Var
import Theorem.Probability.JointRv.AsRV
import Syntax.Term.Expect_Cond_AndEqS
import Syntax.Term.Expect_Cond_Joint
import Syntax.Term.Expect_Cond_Eq
import Initialize.Tactic.Attr.Basic
import Theorem.Probability.SymbolicProbability
open MeasureTheory


/--
An expectation indexed by a coordinate is the integral of the observable against the law of that coordinate.
-/
@[path]
private lemma main
  [MeasurableSpace Ω] [MeasurableSpace α]
  {π : Measure Ω}
  {x : Ω → α}
  {f : α → ℝ}
-- given
  [PSpace π x]
  (_ : AEStronglyMeasurable f (π.map x)) :
-- imply
  Expectation.ofRV π x f = ∫ a, f a ∂(π.map x) := by
-- proof
  simp only [Expectation.ofRV, expectation_real]


-- created on 2023-04-24
-- updated on 2026-11-16
