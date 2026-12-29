import Lemma.Random.OfRVPi.eq.Integral.AEStronglyMeasurable_MapPi
import Initialize.Tactic.Attr.Basic
import Syntax.Term.Var
import Theorem.Probability.JointRv.AsRV
import Syntax.Term.Expect_Cond_AndEqS
import Syntax.Term.Expect_Cond_Joint
import Syntax.Term.Expect_Cond_Eq
open MeasureTheory Random


/--
`𝔼[x: π](x)` equals the Bochner integral of the random variable.
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  {π : Measure Ω} {x : Ω → ℝ} [PSpace π x] :
-- imply
  𝔼[x: π](x) = ∫ ω, x ω ∂π := by
-- proof
  change Expectation.ofRV π x (fun a : ℝ ↦ a) = _
  apply OfRVPi.eq.Integral.AEStronglyMeasurable_MapPi
  apply measurable_id.aestronglyMeasurable


-- created on 2026-10-17
-- updated on 2026-12-12
