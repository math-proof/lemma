import Mathlib.Analysis.Calculus.ParametricIntegral
import Lemma.Random.Sup_NormGrad_V0.lt.Infty.All_MeasurableFun_Prob.In_Ico01.All_IntegrableFun_SSupPropertySetRangeFun_NormGrad_Prob.All_BddAbovePropertySetRangeFun_NormGrad_Prob.LtSup_Integral_SSupPropertySetRangeFun_Norm_Deriv_Infty.All_DifferentiableRealFun_Prob
import Lemma.Random.HasFDerivAt_Sum_SMul_FderivRealFun.All_MeasurableFun.In_Ico1.All_IntegrableFun_SSupPropertySetRangeFun_NormMeasure.All_BddAbovePropertySetRangeFun_NormGrad.LtSup_Integral_SSupPropertySetRangeFun_NormDeriv_Infty.All_DifferentiableRealFun
import Lemma.Random.Measurable_Vkd.of.All_Measurable_Prob
import Lemma.Random.NormVkd.le.MulInvSub1Abs_R.of.In_Ico
import Lemma.Random.Qkd.eq.AddRkd_MulIntegral_Vkd.of.Ne0Real_Joint.In_Ico
import Instance.Dynamics.PolicyTrajectory
open MeasureTheory PolicyGradient Random Real


/--
With continuous states and a density policy, `θ ↦ Q0 θ γ x u` is differentiable with derivative
`γ • ∫ y, fderiv ℝ (fun θ ↦ V0 θ γ y) θ ∂T(· | x, u)` (differentiation under the integral sign).
Continuous-action counterpart of `Random.DifferentiableAt.Fderiv.eq.SMul.of.All_Measurable_Prob.In_Ico.GtInftySup.All_Differentiable_Prob`.
`h₀`, `h₁`: `θ ↦ π_θ(u | x)` is differentiable and its gradient is dominated by `g x u`; `h₂`, `h₃`: `g x` is integrable
over the actions, uniformly in the state (this replaces `|𝒜| * sup ‖∇π‖ < ∞` of the finite-action version);
`h₅`: `(x, u) ↦ π_θ(u | x)` is jointly measurable.
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
  [μ : ReferenceMeasure 𝒜] [MeasurableSingletonClass 𝒜]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {γ : ℝ}
  {R : ℝ}
-- given
  (h₀ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (h₁ : sup[sₜ] (∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖) ∂μ.measure) < ∞)
  (hBdd : ∀ sₜ aₜ, BddAbove (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖))
  (hIntg : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) μ.measure)
  (h₄ : γ ∈ Set.Ico 0 1)
  (h₅ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 => M.prob θ z.1 z.2))
  (hQA : ∀ θ x u,
    (M θ).real
      (((fun ω : ℕ → ℝ × 𝒮 × 𝒜 => (ω 0).2.1) ⁻¹' {x}) ∩
        ((fun ω : ℕ → ℝ × 𝒮 × 𝒜 => (ω 0).2.2) ⁻¹' {u})) ≠ 0)
  (hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1)
  (sₜ : 𝒮)
  (aₜ : 𝒜)
  (θ : Θ) :
-- imply
  DifferentiableAt ℝ (fun θ => M.Q0 θ γ sₜ aₜ) θ ∧
    fderiv ℝ (fun θ => M.Q0 θ γ sₜ aₜ) θ = γ • ∫ y, fderiv ℝ (fun θ => M.V0 R θ γ y) θ ∂(M.trans (sₜ, aₜ)) := by
-- proof
  obtain ⟨C, hC⟩ := Random.Sup_NormGrad_V0.lt.Infty.All_MeasurableFun_Prob.In_Ico01.All_IntegrableFun_SSupPropertySetRangeFun_NormGrad_Prob.All_BddAbovePropertySetRangeFun_NormGrad_Prob.LtSup_Integral_SSupPropertySetRangeFun_Norm_Deriv_Infty.All_DifferentiableRealFun_Prob (M := M) h₀ h₁ hBdd hIntg h₄ h₅ R
  have hV := HasFDerivAt_Sum_SMul_FderivRealFun.All_MeasurableFun.In_Ico1.All_IntegrableFun_SSupPropertySetRangeFun_NormMeasure.All_BddAbovePropertySetRangeFun_NormGrad.LtSup_Integral_SSupPropertySetRangeFun_NormDeriv_Infty.All_DifferentiableRealFun (M := M) h₀ h₁ hBdd hIntg h₄ h₅ R
  have hI : HasFDerivAt (fun θ => ∫ y, M.V0 R θ γ y ∂(M.trans (sₜ, aₜ)))
      (∫ y, fderiv ℝ (fun θ => M.V0 R θ γ y) θ ∂(M.trans (sₜ, aₜ))) θ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun θ y => M.V0 R θ γ y)
      (F' := fun θ y => fderiv ℝ (fun θ => M.V0 R θ γ y) θ) (s := Set.univ) (bound := fun _ => C) Filter.univ_mem
      (Filter.Eventually.of_forall fun θ' => (Measurable_Vkd.of.All_Measurable_Prob (M := M) h₅ R θ' γ).aestronglyMeasurable)
      (Integrable.of_bound (Measurable_Vkd.of.All_Measurable_Prob (M := M) h₅ R θ γ).aestronglyMeasurable
        ((1 - γ)⁻¹ * |R|) (Filter.Eventually.of_forall fun y => NormVkd.le.MulInvSub1Abs_R.of.In_Ico (M := M) h₄ R θ y))
      (StronglyMeasurable_Fderiv.of.All_DifferentiableAt.All_Measurable
        (fun θ' => Measurable_Vkd.of.All_Measurable_Prob (M := M) h₅ R θ' γ)
        (fun y => (hV y θ).differentiableAt)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y θ' _ => by
        have h := hC ⟨(θ', y), rfl⟩
        simpa [gradient, LinearIsometryEquiv.norm_map] using h)
      (integrable_const _)
      (Filter.Eventually.of_forall fun y θ' _ => (hV y θ').differentiableAt.hasFDerivAt)
  have hEq : (fun θ' => M.Q0 θ' γ sₜ aₜ) =
      fun θ' => M.rkd R sₜ aₜ + γ * ∫ y, M.V0 R θ' γ y ∂(M.trans (sₜ, aₜ)) := by
    funext θ'
    exact Qkd.eq.AddRkd_MulIntegral_Vkd.of.Ne0Real_Joint.In_Ico
      (M := M) h₄ (hQA θ' sₜ aₜ) hR
  rw [hEq]
  refine ⟨(hI.differentiableAt.const_mul γ).const_add _, ?_⟩
  rw [fderiv_const_add, fderiv_const_mul hI.differentiableAt, hI.fderiv]


-- created on 2026-10-07
-- updated on 2026-12-11