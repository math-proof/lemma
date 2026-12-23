import Lemma.Real.FderivFun.eq.AddIntegral_SMul.All_Eq.All_ArgsIndentedReal_NeArgsIndentedInterPreimagePreimageFun_Brace_0.All_Measurable.In_Ico.All_IntegrableFun_SSupPropertyMeasure.All_BddAbovePropertyRange.LtSup_Integral_SSupPropertyDeriv_Infty.All_Differentiable
open MeasureTheory PolicyGradient Random Real


/--
Differentiate the Bellman equation by integrating over actions and then
over the transition measure for each state–action pair. The first term
weights the policy gradient by the action value. The second term is the
discounted policy average of the next-state value gradient.
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
  [ν : ReferenceMeasure 𝒜] [MeasurableSingletonClass 𝒜]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {θ : Θ}
  {γ : ℝ}
  {t : ℕ}
  {«\sf{s}» : ℕ → 𝒮}
-- given
  (h₀ : γ ∈ Set.Ico 0 1)
  (h₁ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (h₂ : sup[sₜ] (∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖) ∂ν.measure) < ∞)
  (h₃ : ∀ sₜ aₜ, sup[θ] ‖∇[θ] M.prob θ sₜ aₜ‖ < ∞)
  (h₄ : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) ν.measure) :
-- imply
  let R := Classical.choose M.toStochasticMDP.reward_bdd
  ∇[θ] M.V0 R θ γ («\sf{s}» t) =
    ∫ u, ((M.rkd R («\sf{s}» t) u + γ * ∫ y, M.V0 R θ γ y ∂(M.trans («\sf{s}» t, u))) •
        ∇[θ] M.prob θ («\sf{s}» t) u) ∂ν.measure + γ • ∫ u, M.prob θ («\sf{s}» t) u •
        (∫ y, ∇[θ] M.V0 R θ γ y ∂(M.trans («\sf{s}» t, u))) ∂ν.measure := by
-- proof
  intro R
  set sₜ := «\sf{s}» t
  have hF := bellmanFderivClosed (M := M) (R := R) h₁ h₂ h₃ h₄ h₀
    (inferInstance : StochasticPolicy M.toPolicy).measurable_π sₜ θ
  let dual := (InnerProductSpace.toDual ℝ Θ).symm
  have hmap (f : 𝒜 → Θ →L[ℝ] ℝ) :
    dual (∫ x, f x ∂ν.measure) = ∫ x, dual (f x) ∂ν.measure :=
    (dual.toContinuousLinearEquiv.integral_comp_comm (μ := ν.measure) f).symm
  have hmapState (u : 𝒜) :
    dual (∫ y, fderiv ℝ (fun θ => M.V0 R θ γ y) θ ∂(M.trans (sₜ, u))) =
      ∫ y, dual (fderiv ℝ (fun θ => M.V0 R θ γ y) θ) ∂(M.trans (sₜ, u)) :=
    (dual.toContinuousLinearEquiv.integral_comp_comm
      (μ := (M.trans (sₜ, u) : Measure 𝒮)) (fun y => fderiv ℝ (fun θ => M.V0 R θ γ y) θ)).symm
  simp only [gradient, ← show dual = (InnerProductSpace.toDual ℝ Θ).symm from rfl]
  rw [hF, map_add, map_smul, hmap, hmap]
  simp only [map_smul, hmapState]


-- created on 2023-03-30
-- updated on 2026-12-23
