import Lemma.Random.Prob_Cond.eq.OfRealProb.NeRnDeriv_Measure.NeRnDeriv_Measure.Eq_MulOfReal_RnDeriv_Measure.AbsContJointAS.IsPolicyTrajectory
open MeasureTheory ProbabilityTheory PolicyGradient PolicyGradient.Model Random
open scoped ENNReal.ToRealCoe
open IsPolicyTrajectory


@[path]
private lemma main
  [μ : ReferenceMeasure 𝒮] [ReferenceMeasure 𝒜]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {θ : Θ} {t : ℕ} {sₜ : 𝒮} {aₜ : 𝒜}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
-- given
  (h₀ : M.IsPolicyTrajectory r s a)
  (h₁ : M.AbsContJointAS a s)
  (h₂ : (M θ).prob (a t, s t) (aₜ, sₜ) =
    ENNReal.ofReal (M.prob θ sₜ aₜ) *
      ((M θ).map (s t)).rnDeriv (μ.measure : Measure 𝒮) sₜ)
  (h₃ : ((M θ).map (s t)).rnDeriv (μ.measure : Measure 𝒮) sₜ ≠ 0)
  (h₄ : ((M θ).map (s t)).rnDeriv (μ.measure : Measure 𝒮) sₜ ≠ ⊤) :
-- imply
  have : SinglePSpace (M θ) (a t, s t) := h₀.singlePSpace_as (haj := h₁) θ t
  (ℙ[M θ]((a t) = aₜ | (s t) = sₜ) : ℝ) = M.prob θ sₜ aₜ := by
-- proof
  intro hP
  have hENN :
    ℙ[M θ]((a t) = aₜ | (s t) = sₜ) =
      ENNReal.ofReal (M.prob θ sₜ aₜ) :=
    Prob_Cond.eq.OfRealProb.NeRnDeriv_Measure.NeRnDeriv_Measure.Eq_MulOfReal_RnDeriv_Measure.AbsContJointAS.IsPolicyTrajectory (M := M) h₀ h₁ h₂ h₃ h₄
  rw [hENN]
  exact ENNReal.toReal_ofReal ((inferInstance : StochasticPolicy M.toPolicy).nonneg θ sₜ aₜ)


-- created on 2026-10-21
-- updated on 2026-12-12