import Def.Probability.Moments.Variance
import Lemma.Random.Expect.eq.Integral
import Initialize.Tactic.Attr.Basic
open MeasureTheory Random


@[path]
private lemma main
  [MeasurableSpace Ω]
  {π : Measure Ω} {x y : Ω → ℝ} [PSpace π x] [PSpace π y] :
-- imply
  Cov π x y = ∫ ω, (x ω - ∫ ω', x ω' ∂π) * (y ω - ∫ ω', y ω' ∂π) ∂π := by
-- proof
  unfold Cov
  have hId {z : Ω → ℝ} [PSpace π z] :
    Expectation.ofRV π z (fun a : ℝ ↦ a) = ∫ ω, z ω ∂π := by
    change 𝔼[z: π](z) = _
    apply Expect.eq.Integral
  rw [hId, hId]
  exact OfRVPi.eq.Integral.AEStronglyMeasurable_MapPi (Continuous.aestronglyMeasurable (by fun_prop))


-- created on 2026-10-07
-- updated on 2026-12-12
