import Def.Dynamics.PolicyTrajectory.ContinuousAction
import Lemma.Random.Measurable.Measurable.Measurable.of.All_Eq
import Lemma.Random.PSpacePiPath.All_PSpacePi
import Instance.Probability.Moments.Variance
import Lemma.Random.OfRVPi.eq.Integral.AEStronglyMeasurable_MapPi
import Class.Dynamics.MarkovDecisionProcess
import Instance.Dynamics.PolicyTrajectory
import Initialize.Tactic.Attr.Basic
open MeasureTheory PolicyGradient PolicyGradient.Model Random


/--
Sanity check: `𝔼[state, action, reward : M θ](…)` elaborates by flipping each process to its path RV
(`AsPathRV.process`) and taking their finite joint law.
-/
@[path]
private lemma main
  [MeasurableSpace 𝒮] [ReferenceMeasure 𝒜]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {θ : Θ}
  {γ : ℝ}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
-- given
  (h₀ : ∀ t, (· t) = (r t, s t, a t)) :
-- imply
  have hs : ∀ t, PSpace (M θ) (s t) := fun t =>
    ⟨(Random.Measurable.of.All_Eq.snd.fst h₀ t).aemeasurable⟩
  have ha : ∀ t, PSpace (M θ) (a t) := fun t =>
    ⟨(Random.Measurable.of.All_Eq.snd.snd h₀ t).aemeasurable⟩
  have hr : ∀ t, PSpace (M θ) (r t) := fun t =>
    ⟨(Random.Measurable.of.All_Eq.fst h₀ t).aemeasurable⟩
  have : PSpace (M θ) (AsPathRV.path s) :=
    PSpacePiPath.All_PSpacePi hs
  have : PSpace (M θ) (AsPathRV.path a) :=
    PSpacePiPath.All_PSpacePi ha
  have : PSpace (M θ) (AsPathRV.path r) :=
    PSpacePiPath.All_PSpacePi hr
  𝔼[r, s, a : M θ](∑' t, γ ^ t * r t) =
    ∫ ω, ∑' t, γ ^ t * r t ω ∂(M θ) := by
-- proof
  intro _ _ _ _ _ _
  exact OfRVPi.eq.Integral.AEStronglyMeasurable_MapPi
    (f := fun p : (ℕ → ℝ) × (ℕ → 𝒮) × (ℕ → 𝒜) => ∑' t, γ ^ t * p.1 t)
    ((Measurable.tsum fun t => ((measurable_pi_apply t).comp measurable_fst).const_mul _).aestronglyMeasurable)


-- created on 2026-09-28
-- updated on 2026-12-12