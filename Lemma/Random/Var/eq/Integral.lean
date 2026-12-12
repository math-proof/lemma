import Def.Probability.Moments.Variance
import Lemma.Random.Expect.eq.Integral
import Initialize.Tactic.Attr.Basic
open MeasureTheory Random


@[path]
private lemma main
  [MeasurableSpace Ω]
  {π : Measure Ω} {x : Ω → ℝ} [PSpace π x] :
-- imply
  Var π x = ∫ ω, (x ω - ∫ ω', x ω' ∂π) ^ 2 ∂π := by
-- proof
  change Var π x = _
  unfold Var
  rw [show Expectation.ofRV π x (fun a : ℝ ↦ a) = ∫ ω, x ω ∂π by
    change 𝔼[x: π](x) = _
    apply Expect.eq.Integral]
  exact OfRVPi.eq.Integral.AEStronglyMeasurable_MapPi (Continuous.aestronglyMeasurable (by fun_prop))


-- created on 2026-10-07
-- updated on 2026-12-12
