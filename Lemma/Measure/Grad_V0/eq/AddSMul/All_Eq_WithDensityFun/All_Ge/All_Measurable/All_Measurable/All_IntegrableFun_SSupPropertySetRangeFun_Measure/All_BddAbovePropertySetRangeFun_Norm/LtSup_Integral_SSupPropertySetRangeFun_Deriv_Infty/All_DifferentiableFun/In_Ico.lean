import Lemma.Real.FderivFun.eq.AddIntegral_SMul.All_Eq.All_ArgsIndentedReal_NeArgsIndentedInterPreimagePreimageFun_Brace_0.All_Measurable.In_Ico.All_IntegrableFun_SSupPropertyMeasure.All_BddAbovePropertyRange.LtSup_Integral_SSupPropertyDeriv_Infty.All_Differentiable
open MeasureTheory PolicyGradient Random Real


/--
Policy-gradient recursion with a continuous state space and a continuous action space:
∇V(s[t] = s.bvar[t]) = ∫ u, (rkd + γ * ∫ V0)(s.bvar[t], u) • ∇π(u | s.bvar[t]) du + γ • ∫ y, ℙ(s[t+1] = y | s[t] = s.bvar[t]) • ∇V(s[t+1] = y) dy,
the gradient of the Bellman equations of extract_QVA; both the action sum and the next-state sum of the corresponding discrete-state, discrete-action recursion
become integrals against the reference measures of `𝒜` and `𝒮` (e.g. Lebesgue measures on `ℝ^m`, `ℝ^b`).
The policy `π_θ(u | x)` is a probability density w.r.t. the reference measure of `𝒜` (`Policy`); `V = V0` is
the discounted `Wkd` series, defined on all states (see `Def.Dynamics.PolicyTrajectory.ContinuousAction`);
the action-value in the first integral is the closed form `rkd + γ * ∫ V0 ∂T`, so no reachability hypothesis is needed;
`ℙ(s[t+1] = y | s[t] = x) = P1kd θ p x y = ∫ u, π_θ(u | x) * p x u y du`.
h₁: θ ↦ π_θ(u | x) is differentiable; h₂, hBdd, hIntg: its gradient is dominated by `g x u`, where `g x` is integrable over
the actions uniformly in the state (this replaces `sup ‖∇π‖ < ∞` of the finite-action version, where `∑ u` is
integration against the counting measure); h₃: (x, u) ↦ π_θ(u | x) is jointly measurable; h₄, h₅, h₆: `p x u` is a
nonnegative density of the transition `T(· | x, u)` w.r.t. the reference measure of `𝒮`, jointly measurable in the
action and the next state (for Fubini).
`Θ` is finite-dimensional (the weights `π` have shape `(D,)`).
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [μ : ReferenceMeasure 𝒮] [MeasurableSingletonClass 𝒮]
  [ν : ReferenceMeasure 𝒜] [MeasurableSingletonClass 𝒜]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {θ : Θ}
  {γ : ℝ}
  {t : ℕ}
  {«\sf{s}» : ℕ → 𝒮}
  {p : 𝒮 → 𝒜 → 𝒮 → ℝ}
-- given
  (h₀ : γ ∈ Set.Ico 0 1)
  (h₁ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (h₂ : sup[sₜ] (∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖) ∂ν.measure) < ∞)
  (hBdd : ∀ sₜ aₜ, BddAbove (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖))
  (hIntg : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) ν.measure)
  (h₃ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 => M.prob θ z.1 z.2))
  (h₄ : ∀ x, Measurable (fun z : 𝒜 × 𝒮 => p x z.1 z.2))
  (h₅ : ∀ x u y, p x u y ≥ 0)
  (h₆ : ∀ x u, M.trans (x, u) = (μ.measure : Measure 𝒮).withDensity (fun y => ENNReal.ofReal (p x u y)))
  (R : ℝ) :
-- imply
  ∇[θ] M.V0 R θ γ («\sf{s}» t) =
    ∫ u, ((M.rkd R («\sf{s}» t) u + γ * ∫ y, M.V0 R θ γ y ∂(M.trans («\sf{s}» t, u))) •
        ∇[θ] M.prob θ («\sf{s}» t) u) ∂ν.measure +
      γ • ∫ y, (M.P1kd θ p («\sf{s}» t) y • ∇[θ] M.V0 R θ γ y) ∂μ.measure := by
-- proof
  set sₜ := «\sf{s}» t
  have hF := bellmanFderivClosed (M := M) (R := R) h₁ h₂ hBdd hIntg h₀ h₃ sₜ θ
  obtain ⟨C, hC⟩ := Random.Sup_NormGrad_V0.lt.Infty.All_MeasurableFun_Prob.In_Ico01.All_IntegrableFun_SSupPropertySetRangeFun_NormGrad_Prob.All_BddAbovePropertySetRangeFun_NormGrad_Prob.LtSup_Integral_SSupPropertySetRangeFun_Norm_Deriv_Infty.All_DifferentiableRealFun_Prob (M := M) h₁ h₂ hBdd hIntg h₀ h₃ R
  have hCb : ∀ y, ‖fderiv ℝ (fun θ => M.V0 R θ γ y) θ‖ ≤ C := fun y => by
    have h := hC ⟨(θ, y), rfl⟩
    simpa [gradient, LinearIsometryEquiv.norm_map] using h
  have hgm : StronglyMeasurable (fun y => fderiv ℝ (fun θ => M.V0 R θ γ y) θ) :=
    StronglyMeasurable_Fderiv.of.All_DifferentiableAt.All_Measurable
      (fun θ' => Measurable_Vkd.of.All_Measurable_Prob (M := M) h₃ R θ' γ)
      (fun y => (HasFDerivAt_Sum_SMul_FderivRealFun.All_MeasurableFun.In_Ico1.All_IntegrableFun_SSupPropertySetRangeFun_NormMeasure.All_BddAbovePropertySetRangeFun_NormGrad.LtSup_Integral_SSupPropertySetRangeFun_NormDeriv_Infty.All_DifferentiableRealFun (M := M) h₁ h₂ hBdd hIntg h₀ h₃ R y θ).differentiableAt)
  have hπ1 : ∫ a, M.prob θ sₜ a ∂ν.measure = 1 :=
    (inferInstance : StochasticPolicy M.toPolicy).integral_eq_one θ sₜ
  have hπ : Integrable (M.prob θ sₜ) ReferenceMeasure.measure := by
    refine Integrable.of_integral_ne_zero ?_
    simp [hπ1]
  have hπm : Measurable (M.prob θ sₜ) := (h₃ θ).comp measurable_prodMk_left
  have hp : ∀ u, Measurable (p sₜ u) := fun u => (h₄ sₜ).comp measurable_prodMk_left
  have hd : ∀ u, ∫ y, fderiv ℝ (fun θ => M.V0 R θ γ y) θ ∂(M.trans (sₜ, u)) =
      ∫ y, p sₜ u y • fderiv ℝ (fun θ => M.V0 R θ γ y) θ ∂ReferenceMeasure.measure := fun u => by
    rw [h₆, integral_withDensity_eq_integral_toReal_smul (hp u).ennreal_ofReal
      (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (h₅ sₜ u _)]
  have hi : ∀ u, Integrable (fun y => p sₜ u y • fderiv ℝ (fun θ => M.V0 R θ γ y) θ) ReferenceMeasure.measure := fun u => by
    have hI : Integrable (fun y => fderiv ℝ (fun θ => M.V0 R θ γ y) θ) (M.trans (sₜ, u)) :=
      Integrable.of_bound hgm.aestronglyMeasurable C (Filter.Eventually.of_forall hCb)
    rw [h₆, integrable_withDensity_iff_integrable_smul' (hp u).ennreal_ofReal
      (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top)] at hI
    simpa [ENNReal.toReal_ofReal (h₅ sₜ u _)] using hI
  have hn : ∀ aₜ, ∫ y, ‖M.prob θ sₜ aₜ • (p sₜ aₜ y • fderiv ℝ (fun θ => M.V0 R θ γ y) θ)‖ ∂ReferenceMeasure.measure ≤
      M.prob θ sₜ aₜ * C := fun aₜ => by
    have e : ∫ y, ‖M.prob θ sₜ aₜ • (p sₜ aₜ y • fderiv ℝ (fun θ => M.V0 R θ γ y) θ)‖ ∂ReferenceMeasure.measure =
        ∫ y, M.prob θ sₜ aₜ * ‖fderiv ℝ (fun θ => M.V0 R θ γ y) θ‖ ∂(M.trans (sₜ, aₜ)) := by
      rw [h₆, integral_withDensity_eq_integral_toReal_smul (hp aₜ).ennreal_ofReal
        (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
      congr 1
      funext y
      have hπnn : 0 ≤ M.prob θ sₜ aₜ := (inferInstance : StochasticPolicy M.toPolicy).nonneg θ sₜ aₜ
      rw [ENNReal.toReal_ofReal (h₅ sₜ aₜ y), norm_smul, norm_smul,
        Real.norm_of_nonneg hπnn, Real.norm_of_nonneg (h₅ sₜ aₜ y), smul_eq_mul]
      ring
    have h := norm_integral_le_of_norm_le_const (μ := M.trans (sₜ, aₜ)) (C := C)
      (f := fun y => ‖fderiv ℝ (fun θ => M.V0 R θ γ y) θ‖) (Filter.Eventually.of_forall fun y => by
        rw [norm_norm]
        exact hCb y)
    rw [e, integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (by simpa using h))
      ((inferInstance : StochasticPolicy M.toPolicy).nonneg θ sₜ aₜ)
  have hFm : StronglyMeasurable (fun z : 𝒜 × 𝒮 => M.prob θ sₜ z.1 • (p sₜ z.1 z.2 • fderiv ℝ (fun θ => M.V0 R θ γ z.2) θ)) :=
    (hπm.comp measurable_fst).stronglyMeasurable.smul ((h₄ sₜ).stronglyMeasurable.smul (hgm.comp_measurable measurable_snd))
  have hInt : Integrable (Function.uncurry fun aₜ y => M.prob θ sₜ aₜ • (p sₜ aₜ y • fderiv ℝ (fun θ => M.V0 R θ γ y) θ))
      (ReferenceMeasure.measure.prod ReferenceMeasure.measure) :=
    (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun aₜ => (hi aₜ).smul (M.prob θ sₜ aₜ),
      (hπ.mul_const C).mono' (hFm.norm.integral_prod_right' (ν := ReferenceMeasure.measure)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun aₜ => by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          exact hn aₜ)⟩
  have hsum : ∫ aₜ, (M.prob θ sₜ aₜ • ∫ y, fderiv ℝ (fun θ => M.V0 R θ γ y) θ ∂(M.trans (sₜ, aₜ))) ∂ReferenceMeasure.measure =
      ∫ y, (M.P1kd θ p sₜ y • fderiv ℝ (fun θ => M.V0 R θ γ y) θ) ∂ReferenceMeasure.measure := calc
    _ = ∫ aₜ, ∫ y, M.prob θ sₜ aₜ • (p sₜ aₜ y • fderiv ℝ (fun θ => M.V0 R θ γ y) θ) ∂ReferenceMeasure.measure ∂ReferenceMeasure.measure := by
      congr 1
      funext u
      rw [hd u, integral_smul]
    _ = ∫ y, ∫ aₜ, M.prob θ sₜ aₜ • (p sₜ aₜ y • fderiv ℝ (fun θ => M.V0 R θ γ y) θ) ∂ReferenceMeasure.measure ∂ReferenceMeasure.measure :=
      integral_integral_swap hInt
    _ = _ := by
      congr 1
      funext y
      simp only [smul_smul, integral_smul_const, Model.P1kd]
  have hint₁ : (InnerProductSpace.toDual ℝ Θ).symm (∫ aₜ, (M.rkd R sₜ aₜ + γ * ∫ y, M.V0 R θ γ y ∂(M.trans (sₜ, aₜ))) • fderiv ℝ (fun θ => M.prob θ sₜ aₜ) θ ∂ReferenceMeasure.measure) =
      ∫ aₜ, (InnerProductSpace.toDual ℝ Θ).symm ((M.rkd R sₜ aₜ + γ * ∫ y, M.V0 R θ γ y ∂(M.trans (sₜ, aₜ))) • fderiv ℝ (fun θ => M.prob θ sₜ aₜ) θ) ∂ReferenceMeasure.measure := by
    have h := (InnerProductSpace.toDual ℝ Θ).symm.toContinuousLinearEquiv.integral_comp_comm
      (μ := ReferenceMeasure.measure) (fun aₜ => (M.rkd R sₜ aₜ + γ * ∫ y, M.V0 R θ γ y ∂(M.trans (sₜ, aₜ))) • fderiv ℝ (fun θ => M.prob θ sₜ aₜ) θ)
    simpa using h.symm
  have hint₂ : (InnerProductSpace.toDual ℝ Θ).symm (∫ y, M.P1kd θ p sₜ y • fderiv ℝ (fun θ => M.V0 R θ γ y) θ ∂ReferenceMeasure.measure) =
      ∫ y, (InnerProductSpace.toDual ℝ Θ).symm (M.P1kd θ p sₜ y • fderiv ℝ (fun θ => M.V0 R θ γ y) θ) ∂ReferenceMeasure.measure := by
    have h := (InnerProductSpace.toDual ℝ Θ).symm.toContinuousLinearEquiv.integral_comp_comm
      (μ := ReferenceMeasure.measure) (fun y => M.P1kd θ p sₜ y • fderiv ℝ (fun θ => M.V0 R θ γ y) θ)
    simpa using h.symm
  simp only [gradient]
  rw [hF, hsum, map_add, map_smul, hint₁, hint₂]
  simp [map_smul]


-- created on 2023-03-30
-- updated on 2026-12-11