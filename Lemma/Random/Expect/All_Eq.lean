import Syntax.Term.Var
import Theorem.Probability.JointRv.AsRV
import Syntax.Term.Expect_Cond_AndEqS
import Syntax.Term.Expect_Cond_Joint
import Syntax.Term.Expect_Cond_Eq
import Instance.Probability.SymbolicProbability
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  [MeasurableSpace α]
  {π : Measure Ω}
  {x : Ω → α} [PSpace π x]
  {f g : α → ℝ}
-- given
  (h : ∀ a, f a = g a) :
-- imply
  𝔼[x: π](f x) = 𝔼[x: π](g x) := by
-- proof
  simp only [h]


-- created on 2023-04-04
-- updated on 2026-12-10
