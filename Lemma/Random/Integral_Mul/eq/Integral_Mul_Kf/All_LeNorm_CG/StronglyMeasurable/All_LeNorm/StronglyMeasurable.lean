import Lemma.Random.All_FunctionStronglyMeasurable_All_FunctionAll_LeNorm_CGEqIntegralS_Mul.All_LeNorm.StronglyMeasurable
open MeasureTheory ProbabilityTheory PolicyGradient PolicyGradient.Model Random Finset


/--
`𝔼[G(ω[t]) * f(ω[t+j])] = 𝔼[G(ω[t]) * Kf θ f j (ω[t])]` for bounded strongly measurable `f`, `G`
(continuous-action model).
-/
@[path]
private lemma main
  [MeasurableSpace 𝒮] [ReferenceMeasure 𝒜]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {f G : ℝ × 𝒮 × 𝒜 → ℝ}
  {C C₀ : ℝ}
-- given
  (h₀ : StronglyMeasurable f)
  (h₁ : ∀ z, ‖f z‖ ≤ C)
  (h₂ : StronglyMeasurable G)
  (h₃ : ∀ z, ‖G z‖ ≤ C₀)
  (θ : Θ)
  (t j : ℕ) :
-- imply
  ∫ ω, G (ω t) * f (ω (t + j)) ∂(M θ) = ∫ ω, G (ω t) * M.Kf θ f j (ω t) ∂(M θ) :=
-- proof
  All_FunctionStronglyMeasurable_All_FunctionAll_LeNorm_CGEqIntegralS_Mul.All_LeNorm.StronglyMeasurable
    (M := M) h₀ h₁ θ j t
    (G := fun h => G (h ⟨t, mem_Iic.2 le_rfl⟩))
    (h₂.comp_measurable (measurable_pi_apply _)) (CG := C₀) (fun _ => h₃ _)


-- created on 2026-11-13
-- updated on 2026-12-11