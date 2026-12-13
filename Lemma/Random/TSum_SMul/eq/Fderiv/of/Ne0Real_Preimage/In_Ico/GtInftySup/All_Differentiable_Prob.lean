import Syntax.Order.Sup
import Lemma.Random.HasFDerivAt_Sum_SMul_FderivRealFun.All_MeasurableFun.In_Ico1.All_IntegrableFun_SSupPropertySetRangeFun_NormMeasure.All_BddAbovePropertySetRangeFun_NormGrad.LtSup_Integral_SSupPropertySetRangeFun_NormDeriv_Infty.All_DifferentiableRealFun
import Lemma.Random.Fderiv_V.eq.Fderiv_Vc.of.Ne0Real_Preimage.In_Ico.GtInftySup.All_Differentiable_Prob
import Lemma.Random.Differentiable_RealPreimageS.of.All_LeIntegral.All_Integrable.All_LeNormFderiv.All_Differentiable_Prob.All_Measurable_Prob.All_EqWithDensity
import Lemma.Random.Integral.eq.MulRealPreimageSIntegral_MulEqS.of.All_EqWithDensity
import Lemma.Random.Integral_MulEqS.eq.MulRealW.of.All_LeNorm.StronglyMeasurable.All_EqWithDensity
import Lemma.Random.MEq_Clip.of.All_Eq.All_EqWithDensity
import Lemma.Random.Wkd.eq.Integral_Kf
import Lemma.Random.NormClip.le.Abs_R
import Instance.Dynamics.PolicyTrajectory
open MeasureTheory ProbabilityTheory Topology PolicyGradient PolicyGradient.Model Random Set Real


private lemma cond_r_W
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮] [Fintype 𝒮]
  [ReferenceMeasure 𝒜] [DecidableEq 𝒮]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
  {θ : Θ}
  {t k : ℕ}
  {sₜ : 𝒮}
-- given
  (h₀ : ∀ t, (· t) = (r t, s t, a t))
  (hP : (M θ).real (s t ⁻¹' {sₜ}) ≠ 0) :
-- imply
  let R := M.toStochasticMDP.reward_bdd.choose
  ∫ ω, r (t + k) ω ∂(M θ)[|s t ⁻¹' {sₜ}] =
    ∫ z, M.Kf θ (fun z => clip z.1 (-R) R) k z ∂(M.stageK θ sₜ) := by
-- proof
  set R := M.toStochasticMDP.reward_bdd.choose
  have hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1 :=
    M.toStochasticMDP.reward_bdd.choose_spec
  dsimp only
  have hf : StronglyMeasurable (fun z : ℝ × 𝒮 × 𝒜 => clip z.1 (-R) R) := by
    unfold clip
    exact ((measurable_fst.max measurable_const).min measurable_const).stronglyMeasurable
  have hC : ∀ z : ℝ × 𝒮 × 𝒜, ‖clip z.1 (-R) R‖ ≤ |R| :=
    fun z => NormClip.le.Abs_R _ _
  rw [Integral.eq.MulRealPreimageSIntegral_MulEqS.of.All_EqWithDensity h₀]
  have h₂ :
    ∫ ω, (if s t ω = sₜ then (1:ℝ) else 0) * r (t + k) ω ∂(M θ) =
      ∫ ω, (if s t ω = sₜ then (1:ℝ) else 0) *
        clip (ω (t + k)).1 (-R) R ∂(M θ) :=
    integral_congr_ae
      ((MEq_Clip.of.All_Eq.All_EqWithDensity h₀ (M := M) θ (t + k)).mono fun ω h => by
        dsimp only
        rw [h])
  rw [h₂, Integral_MulEqS.eq.MulRealW.of.All_LeNorm.StronglyMeasurable.All_EqWithDensity
    h₀ (M := M) hf hC θ t k sₜ, inv_mul_cancel_left₀ hP]

/--
On a reachable state, `∑' k, γ ^ k • ∇ 𝔼[r[t+k] | s[t] = x] = ∇ V(s[t] = x)`.
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮] [Fintype 𝒮] [DecidableEq 𝒮]
  [μ : ReferenceMeasure 𝒜]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {γ : ℝ}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
  {t : ℕ}
  {sₜ : 𝒮}
  {θ : Θ}
-- given
  (h₀ : γ ∈ Set.Ico 0 1)
  (h₁ : ∀ t, (· t) = (r t, s t, a t))
  (hπ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 => M.prob θ z.1 z.2))
  (h₂ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (h₃ : sup[sₜ] (∫ u, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ u‖) ∂μ.measure) < ∞)
  (hBdd : ∀ sₜ aₜ, BddAbove (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖))
  (hIntg : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) μ.measure)
  (h₄ : (M θ).real (s t ⁻¹' {sₜ}) ≠ 0) :
-- imply
  ∑' k, γ ^ k • fderiv ℝ (fun θ => ∫ ω, r (t + k) ω ∂(M θ)[|s t ⁻¹' {sₜ}]) θ =
    fderiv ℝ (fun θ => M.V θ γ t sₜ) θ := by
-- proof
  set R := M.toStochasticMDP.reward_bdd.choose
  obtain ⟨Cg, hCgbound⟩ := id h₃
  have h₅le : ∀ sₜ, ∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖) ∂μ.measure ≤ Cg := fun x => hCgbound ⟨x, rfl⟩
  have h₃grad := h₃
  have hc : ContinuousAt (fun θ' => (M θ').real (s t ⁻¹' {sₜ})) θ :=
    (Differentiable_RealPreimageS.of.All_LeIntegral.All_Integrable.All_LeNormFderiv.All_Differentiable_Prob.All_Measurable_Prob.All_EqWithDensity
      (M := M) h₁ hπ h₂ h₅le hBdd hIntg t sₜ θ).continuousAt
  have hk : ∀ k, fderiv ℝ (fun θ => ∫ ω, r (t + k) ω ∂(M θ)[|s t ⁻¹' {sₜ}]) θ =
      fderiv ℝ (fun θ => M.Wkd R θ k sₜ) θ := by
    intro k
    have hW : (fun θ => M.Wkd R θ k sₜ) =
        fun θ => ∫ z, M.Kf θ (fun z => clip z.1 (-R) R) k z
          ∂(M.stageK θ sₜ) :=
      funext fun θ => Wkd.eq.Integral_Kf (M := M) R θ k sₜ
    refine (Filter.EventuallyEq.fderiv_eq ?_).trans (by rw [hW])
    filter_upwards [hc.eventually_ne h₄] with θ' h
    exact cond_r_W (θ := θ') h₁ h
  simp_rw [hk]
  rw [Fderiv_V.eq.Fderiv_Vc.of.Ne0Real_Preimage.In_Ico.GtInftySup.All_Differentiable_Prob
    (M := M) h₀ h₁ hπ h₂ h₃ hBdd hIntg h₄,
    (HasFDerivAt_Sum_SMul_FderivRealFun.All_MeasurableFun.In_Ico1.All_IntegrableFun_SSupPropertySetRangeFun_NormMeasure.All_BddAbovePropertySetRangeFun_NormGrad.LtSup_Integral_SSupPropertySetRangeFun_NormDeriv_Infty.All_DifferentiableRealFun
      (M := M) h₂ h₃grad hBdd hIntg h₀ hπ R sₜ θ).fderiv]


-- created on 2026-10-06
-- updated on 2026-12-13