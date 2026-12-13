import Lemma.Random.MEq_Clip.of.All_Eq.All_EqWithDensity
import Lemma.Random.NormClip.le.Abs_R
import Instance.Dynamics.PolicyTrajectory
open MeasureTheory ProbabilityTheory PolicyGradient PolicyGradient.Model Random


/--
Rewards of the continuous-action trajectory model are bounded, hence so is every
conditional expected reward: \(\lVert\mathbb{E}[r[t] \mid B]\rVert \le |R|\) for the bound carried by the model
(the conditional measure is \(0\) on null events).
-/
@[path]
private lemma main
  [MeasurableSpace 𝒮] [ReferenceMeasure 𝒜]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {θ : Θ}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
-- given
  (h₀ : ∀ t, (· t) = (r t, s t, a t))
  (B : Set (ℕ → ℝ × 𝒮 × 𝒜))
  (t : ℕ) :
-- imply
  let R := M.toStochasticMDP.reward_bdd.choose
  ‖∫ ω, r t ω ∂(M θ)[|B]‖ ≤ |R| := by
-- proof
  set R := M.toStochasticMDP.reward_bdd.choose
  have hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1 :=
    M.toStochasticMDP.reward_bdd.choose_spec
  have hae : ∀ᵐ ω ∂(M θ)[|B], ‖r t ω‖ ≤ |R| :=
    cond_absolutelyContinuous.ae_le
      ((MEq_Clip.of.All_Eq.All_EqWithDensity h₀ (M := M) θ t).mono fun ω h => by
        rw [h]
        exact NormClip.le.Abs_R R _)
  if hB : M θ B = 0 then
    rw [cond_eq_zero_of_meas_eq_zero hB]
    simp
  else
    have := cond_isProbabilityMeasure (μ := M θ) hB
    simpa using norm_integral_le_of_norm_le_const hae


-- created on 2026-09-26
-- updated on 2026-12-13