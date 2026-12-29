import Syntax.Term.Var
import Theorem.Probability.JointRv.AsRV
import Syntax.Term.Expect_Cond_AndEqS
import Syntax.Term.Expect_Cond_Joint
import Syntax.Term.Expect_Cond_Eq
import Theorem.Probability.SymbolicProbability
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  [MeasurableSpace α]
  {π : Measure Ω}
  {x : Ω → α} [PSpace π x]
  {f g : α → ℝ}
-- given
  (hf : Integrable f (π.map x))
  (hg : Integrable g (π.map x)) :
-- imply
  𝔼[x: π](f x) + 𝔼[x: π](g x) = 𝔼[x: π](f x + g x) := by
-- proof
  simp only [Expectation.asRV_function, Expectation.ofRV, expectation_real]
  rw [integral_add hf hg]


-- created on 2023-04-13
-- updated on 2026-11-19
