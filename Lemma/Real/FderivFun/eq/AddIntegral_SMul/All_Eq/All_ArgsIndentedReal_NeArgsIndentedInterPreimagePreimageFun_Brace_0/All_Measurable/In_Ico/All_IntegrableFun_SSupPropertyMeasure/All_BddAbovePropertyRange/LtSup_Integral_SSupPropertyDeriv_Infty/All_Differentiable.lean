import Lemma.Random.Vkd.eq.Integral_MulProbQkd.of.In_Ico.All_Measurable_Prob
import Lemma.Real.DifferentiableAtFun.et.FderivFun.eq.SMul_Integral.All_Eq.All_ArgsIndentedReal_NeArgsIndentedInterPreimageFun_Brace_0.All_Measurable.In_Ico.All_IntegrableFun_SSupMeasure.All_BddAboveProperty.LtSup_Integral_SSupDeriv_Infty.All_Differentiable
import Lemma.Random.MeasurableFun_Q0.All_Eq_1.All_ArgsIndentedReal_NeArgsIndentedInterPreimageFun_12_Brace_PreimageFun_2.In_Ico01.All_MeasurableFun_Prob
import Lemma.Random.NormQ0.le.Add_Mul_MulInvSub1_Abs.All_Eq_1.Ne_0.In_Ico01
open MeasureTheory PolicyGradient Random Real
set_option maxHeartbeats 900000


/--
gradient of the Bellman equation for the closed-form value function with continuous states and a density policy:
`fderiv V0(x) = ∫ u, Q0(x, u) • fderiv π(u | x) du + γ • ∫ u, π(u | x) • ∫ y, fderiv V0(y) ∂T(· | x, u) du`.
Both action sums become integrals against the reference measure of `𝒜` (differentiated under the integral sign).
`h₀`, `h₁`: `θ ↦ π_θ(u | x)` is differentiable and its gradient is dominated by `g x u`; `h₂`, `h₃`: `g x` is integrable
over the actions, uniformly in the state (this replaces `|𝒜| * sup ‖∇π‖ < ∞` of the finite-action version);
`h₅`: `(x, u) ↦ π_θ(u | x)` is jointly measurable.
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
  [μ : ReferenceMeasure 𝒜] [MeasurableSingletonClass 𝒜]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {γ R : ℝ}
-- given
  (h₀ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (h₁ : sup[sₜ] (∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖) ∂μ.measure) < ∞)
  (h₂ : ∀ sₜ aₜ, BddAbove (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖))
  (h₃ : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) μ.measure)
  (h₄ : γ ∈ Set.Ico 0 1)
  (h₅ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 => M.prob θ z.1 z.2))
  (hQA : ∀ θ x u,
    (M θ).real
      (((fun ω : ℕ → ℝ × 𝒮 × 𝒜 => (ω 0).2.1) ⁻¹' {x}) ∩
        ((fun ω : ℕ → ℝ × 𝒮 × 𝒜 => (ω 0).2.2) ⁻¹' {u})) ≠ 0)
  (hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1)
  (sₜ : 𝒮)
  (θ : Θ) :
-- imply
  fderiv ℝ (fun θ => M.V0 R θ γ sₜ) θ =
    ∫ u, M.Q0 θ γ sₜ u • fderiv ℝ (fun θ => M.prob θ sₜ u) θ ∂μ.measure +
      γ • ∫ u, M.prob θ sₜ u • ∫ y, fderiv ℝ (fun θ => M.V0 R θ γ y) θ ∂(M.trans (sₜ, u)) ∂μ.measure := by
-- proof
  have hStoch : StochasticPolicy M.toPolicy := inferInstance
  let g : 𝒮 → 𝒜 → ℝ :=
    fun sₜ aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)
  obtain ⟨Cg, hCg⟩ := id h₁
  have hg : ∀ x, ∫ u, g x u ∂ReferenceMeasure.measure ≤ Cg := fun x => hCg ⟨x, rfl⟩
  have hgInt : ∀ x, Integrable (g x) ReferenceMeasure.measure := h₃
  have hC : ∀ θ sₜ aₜ, ‖fderiv ℝ (fun θ => M.prob θ sₜ aₜ) θ‖ ≤ g sₜ aₜ := fun θ sₜ aₜ => by
    have : ‖∇[θ] M.prob θ sₜ aₜ‖ ≤ g sₜ aₜ := le_csSup (h₂ sₜ aₜ) ⟨θ, rfl⟩
    simpa [gradient, LinearIsometryEquiv.norm_map] using this
  obtain ⟨C, hCV⟩ := Random.Sup_NormGrad_V0.lt.Infty.All_MeasurableFun_Prob.In_Ico01.All_IntegrableFun_SSupPropertySetRangeFun_NormGrad_Prob.All_BddAbovePropertySetRangeFun_NormGrad_Prob.LtSup_Integral_SSupPropertySetRangeFun_Norm_Deriv_Infty.All_DifferentiableRealFun_Prob (M := M) h₀ h₁ h₂ h₃ h₄ h₅ R
  have hQ := fun u θ => DifferentiableAtFun.et.FderivFun.eq.SMul_Integral.All_Eq.All_ArgsIndentedReal_NeArgsIndentedInterPreimageFun_Brace_0.All_Measurable.In_Ico.All_IntegrableFun_SSupMeasure.All_BddAboveProperty.LtSup_Integral_SSupDeriv_Infty.All_Differentiable (M := M) h₀ h₁ h₂ h₃ h₄ h₅ hQA hR sₜ u θ
  have hQb : ∀ θ u, ‖M.Q0 θ γ sₜ u‖ ≤ |R| + γ * ((1 - γ)⁻¹ * |R|) :=
    fun θ u =>
      NormQ0.le.Add_Mul_MulInvSub1_Abs.All_Eq_1.Ne_0.In_Ico01 (M := M) h₄ (θ := θ) (sₜ := sₜ) (aₜ := u)
        (by intro h0; exact hQA θ sₜ u (by simp [Measure.real, h0]))
        hR
  have hQ' : ∀ θ u, ‖fderiv ℝ (fun θ => M.Q0 θ γ sₜ u) θ‖ ≤ γ * C := fun θ u => by
    have h := norm_integral_le_of_norm_le_const (μ := M.trans (sₜ, u)) (C := C)
      (f := fun y => fderiv ℝ (fun θ => M.V0 R θ γ y) θ) (Filter.Eventually.of_forall fun y => by
        have h := hCV ⟨(θ, y), rfl⟩
        simpa [gradient, LinearIsometryEquiv.norm_map] using h)
    rw [(hQ u θ).2, norm_smul, Real.norm_of_nonneg h₄.1]
    exact mul_le_mul_of_nonneg_left (by simpa using h) h₄.1
  have hD := HasFDerivAt.LeNorm.of.All_LeNormFderiv.All_LeNorm.All_Differentiable.All_Measurable.Integrable.All_LeNormFderiv.All_EqIntegral_1.All_Ge_0.All_Differentiable.All_Measurable
    (ν := ReferenceMeasure.measure) (f := fun θ u => M.prob θ sₜ u)
    (G := fun θ u => M.Q0 θ γ (sₜ, u).1 (sₜ, u).2) (g := g sₜ)
    (B₀ := |R| + γ * ((1 - γ)⁻¹ * |R|)) (B₁ := γ * C)
    (fun θ => (h₅ θ).comp (measurable_prodMk_left (x := sₜ))) (h₀ sₜ) (fun θ u => hStoch.nonneg θ sₜ u)
    (fun θ => hStoch.integral_eq_one θ sₜ) (fun θ u => hC θ sₜ u) (hgInt sₜ)
    (fun θ => (MeasurableFun_Q0.All_Eq_1.All_ArgsIndentedReal_NeArgsIndentedInterPreimageFun_12_Brace_PreimageFun_2.In_Ico01.All_MeasurableFun_Prob (M := M) h₅ h₄
      (fun y u => hQA θ y u) hR).comp (measurable_prodMk_left (x := sₜ)))
    (fun u θ => (hQ u θ).1) hQb hQ' θ
  have hb : (fun θ => M.V0 R θ γ sₜ) = fun θ => ∫ u, M.prob θ sₜ u * M.Q0 θ γ sₜ u ∂ReferenceMeasure.measure := by
    funext θ'
    have hB := Vkd.eq.Integral_MulProbQkd.of.In_Ico.All_Measurable_Prob (M := M) h₅ h₄ R θ' sₜ
    have hπi : Integrable (M.prob θ' sₜ) ReferenceMeasure.measure :=
      Integrable.of_integral_ne_zero (by erw [hStoch.integral_eq_one θ' sₜ]; exact one_ne_zero)
    have hπm : Measurable (M.prob θ' sₜ) := (h₅ θ').comp measurable_prodMk_left
    have hr : Integrable (fun u => M.prob θ' sₜ u * M.rkd R sₜ u) ReferenceMeasure.measure :=
      (hπi.mul_const |R|).mono'
        (hπm.mul ((MeasurableRkd (M := M) R).comp measurable_prodMk_left)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [norm_mul]; erw [Real.norm_of_nonneg (hStoch.nonneg θ' sₜ u)]
          exact mul_le_mul_of_nonneg_left (NormRkd.le.Abs_R (M := M) R sₜ u) (hStoch.nonneg θ' sₜ u))
    have hTm : Measurable (fun u => ∫ y, M.V0 R θ' γ y ∂(M.trans (sₜ, u))) :=
      ((StronglyMeasurable.integral_kernel_prod_right' (κ := M.transK)
        (f := fun z : (𝒮 × 𝒜) × 𝒮 => M.V0 R θ' γ z.2)
        ((MeasurableV0.All_MeasurableFun_Prob (M := M) h₅ R γ θ').stronglyMeasurable.comp_measurable
          measurable_snd)).measurable).comp measurable_prodMk_left
    have hv : Integrable (fun u => M.prob θ' sₜ u * ∫ y, M.V0 R θ' γ y ∂(M.trans (sₜ, u)))
        ReferenceMeasure.measure :=
      (hπi.mul_const ((1 - γ)⁻¹ * |R|)).mono' (hπm.mul hTm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          have h := norm_integral_le_of_norm_le_const (μ := M.trans (sₜ, u))
            (Filter.Eventually.of_forall fun y => NormV0.le.MulInvSub1_Abs.In_Ico01 (M := M) h₄ R θ' y)
          rw [norm_mul]; erw [Real.norm_of_nonneg (hStoch.nonneg θ' sₜ u)]
          exact mul_le_mul_of_nonneg_left (by simpa using h) (hStoch.nonneg θ' sₜ u))
    have e : (fun u => M.prob θ' sₜ u * M.Q0 θ' γ sₜ u) =
        fun u => M.prob θ' sₜ u * M.rkd R sₜ u +
          γ * (M.prob θ' sₜ u * ∫ y, M.V0 R θ' γ y ∂(M.trans (sₜ, u))) := by
      funext u
      rw [Qkd.eq.AddRkd_MulIntegral_Vkd.of.Ne0Real_Joint.In_Ico
        (M := M) h₄ (hQA θ' sₜ u) hR]
      ring
    rw [hB, e, integral_add hr (hv.const_mul γ), integral_const_mul]
  have hV : HasFDerivAt (fun θ => M.V0 R θ γ sₜ)
      (∫ u, M.prob θ sₜ u • fderiv ℝ (fun θ => M.Q0 θ γ sₜ u) θ ∂ReferenceMeasure.measure +
        ∫ u, M.Q0 θ γ sₜ u • fderiv ℝ (fun θ => M.prob θ sₜ u) θ ∂ReferenceMeasure.measure) θ := by
    simpa only [hb] using hD.1
  have hπQ : ∫ u, M.prob θ sₜ u • fderiv ℝ (fun θ => M.Q0 θ γ sₜ u) θ ∂ReferenceMeasure.measure =
      γ • ∫ u, M.prob θ sₜ u • ∫ y, fderiv ℝ (fun θ => M.V0 R θ γ y) θ ∂(M.trans (sₜ, u)) ∂ReferenceMeasure.measure := by
    rw [← integral_smul]
    congr 1
    funext u
    rw [(hQ u θ).2, smul_comm]
  rw [hV.fderiv, hπQ, add_comm]


/--
Same gradient identity with the closed form `rkd + γ * ∫ V0` in place of `Q0`, so the joint atom is not required.
-/
lemma bellmanFderivClosed
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
  [ReferenceMeasure 𝒜] [MeasurableSingletonClass 𝒜]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {γ R : ℝ}
  (h₀ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (h₁ : sup[sₜ] (∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖) ∂ReferenceMeasure.measure) < ∞)
  (h₂ : ∀ sₜ aₜ, BddAbove (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖))
  (h₃ : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) ReferenceMeasure.measure)
  (h₄ : γ ∈ Set.Ico 0 1)
  (h₅ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 => M.prob θ z.1 z.2))
  (sₜ : 𝒮)
  (θ : Θ) :
  fderiv ℝ (fun θ => M.V0 R θ γ sₜ) θ =
    ∫ u, (M.rkd R sₜ u + γ * ∫ y, M.V0 R θ γ y ∂(M.trans (sₜ, u))) •
        fderiv ℝ (fun θ => M.prob θ sₜ u) θ ∂ReferenceMeasure.measure +
      γ • ∫ u, M.prob θ sₜ u •
        ∫ y, fderiv ℝ (fun θ => M.V0 R θ γ y) θ ∂(M.trans (sₜ, u)) ∂ReferenceMeasure.measure := by
  have hStoch : StochasticPolicy M.toPolicy := inferInstance
  let g : 𝒮 → 𝒜 → ℝ :=
    fun sₜ aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)
  obtain ⟨Cg, hCg⟩ := id h₁
  have hg : ∀ x, ∫ u, g x u ∂ReferenceMeasure.measure ≤ Cg := fun x => hCg ⟨x, rfl⟩
  have hgInt : ∀ x, Integrable (g x) ReferenceMeasure.measure := h₃
  have hC : ∀ θ sₜ aₜ, ‖fderiv ℝ (fun θ => M.prob θ sₜ aₜ) θ‖ ≤ g sₜ aₜ := fun θ sₜ aₜ => by
    have : ‖∇[θ] M.prob θ sₜ aₜ‖ ≤ g sₜ aₜ := le_csSup (h₂ sₜ aₜ) ⟨θ, rfl⟩
    simpa [gradient, LinearIsometryEquiv.norm_map] using this
  obtain ⟨C, hCV⟩ :=
    Random.Sup_NormGrad_V0.lt.Infty.All_MeasurableFun_Prob.In_Ico01.All_IntegrableFun_SSupPropertySetRangeFun_NormGrad_Prob.All_BddAbovePropertySetRangeFun_NormGrad_Prob.LtSup_Integral_SSupPropertySetRangeFun_Norm_Deriv_Infty.All_DifferentiableRealFun_Prob
      (M := M) h₀ h₁ h₂ h₃ h₄ h₅ R
  let Qf (θ' : Θ) (aₜ : 𝒜) : ℝ :=
    M.rkd R sₜ aₜ + γ * ∫ y, M.V0 R θ' γ y ∂(M.trans (sₜ, aₜ))
  have hVfd :=
    HasFDerivAt_Sum_SMul_FderivRealFun.All_MeasurableFun.In_Ico1.All_IntegrableFun_SSupPropertySetRangeFun_NormMeasure.All_BddAbovePropertySetRangeFun_NormGrad.LtSup_Integral_SSupPropertySetRangeFun_NormDeriv_Infty.All_DifferentiableRealFun
      (M := M) h₀ h₁ h₂ h₃ h₄ h₅ R
  have hI : ∀ θ' u, HasFDerivAt (fun θ'' => ∫ y, M.V0 R θ'' γ y ∂(M.trans (sₜ, u)))
      (∫ y, fderiv ℝ (fun θ'' => M.V0 R θ'' γ y) θ' ∂(M.trans (sₜ, u))) θ' := fun θ' u =>
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun θ'' y => M.V0 R θ'' γ y)
      (F' := fun θ'' y => fderiv ℝ (fun θ'' => M.V0 R θ'' γ y) θ'') (s := Set.univ) (bound := fun _ => C)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun θ'' =>
        (MeasurableV0.All_MeasurableFun_Prob (M := M) h₅ R γ θ'').aestronglyMeasurable)
      (Integrable.of_bound (MeasurableV0.All_MeasurableFun_Prob (M := M) h₅ R γ θ').aestronglyMeasurable
        ((1 - γ)⁻¹ * |R|)
        (Filter.Eventually.of_forall fun y => NormV0.le.MulInvSub1_Abs.In_Ico01 (M := M) h₄ R θ' y))
      (StronglyMeasurable_Fderiv.of.All_DifferentiableAt.All_Measurable
        (fun θ'' => MeasurableV0.All_MeasurableFun_Prob (M := M) h₅ R γ θ'')
        (fun y => (hVfd y θ').differentiableAt)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y θ'' _ => by
        have h := hCV ⟨(θ'', y), rfl⟩
        simpa [gradient, LinearIsometryEquiv.norm_map] using h)
      (integrable_const _)
      (Filter.Eventually.of_forall fun y θ'' _ => (hVfd y θ'').differentiableAt.hasFDerivAt)
  have hQ : ∀ u θ', DifferentiableAt ℝ (fun θ'' => Qf θ'' u) θ' ∧
      fderiv ℝ (fun θ'' => Qf θ'' u) θ' =
        γ • ∫ y, fderiv ℝ (fun θ'' => M.V0 R θ'' γ y) θ' ∂(M.trans (sₜ, u)) := fun u θ' => by
    have hEq : (fun θ'' => Qf θ'' u) =
        fun θ'' => M.rkd R sₜ u + γ * ∫ y, M.V0 R θ'' γ y ∂(M.trans (sₜ, u)) := rfl
    rw [hEq]
    refine ⟨((hI θ' u).differentiableAt.const_mul γ).const_add _, ?_⟩
    rw [fderiv_const_add, fderiv_const_mul (hI θ' u).differentiableAt, (hI θ' u).fderiv]
  have hQb : ∀ θ' u, ‖Qf θ' u‖ ≤ |R| + γ * ((1 - γ)⁻¹ * |R|) := fun θ' u => by
    refine (norm_add_le _ _).trans ?_
    refine add_le_add (NormRkd.le.Abs_R (M := M) R sₜ u) ?_
    simpa only [norm_mul, Real.norm_of_nonneg h₄.1] using mul_le_mul_of_nonneg_left
      ((norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall fun y =>
          NormV0.le.MulInvSub1_Abs.In_Ico01 (M := M) h₄ R θ' y)).trans_eq (by simp))
      h₄.1
  have hQ' : ∀ θ' u, ‖fderiv ℝ (fun θ'' => Qf θ'' u) θ'‖ ≤ γ * C := fun θ' u => by
    have h := norm_integral_le_of_norm_le_const (μ := M.trans (sₜ, u)) (C := C)
      (f := fun y => fderiv ℝ (fun θ'' => M.V0 R θ'' γ y) θ')
      (Filter.Eventually.of_forall fun y => by
        have h := hCV ⟨(θ', y), rfl⟩
        simpa [gradient, LinearIsometryEquiv.norm_map] using h)
    rw [(hQ u θ').2, norm_smul, Real.norm_of_nonneg h₄.1]
    exact mul_le_mul_of_nonneg_left (by simpa using h) h₄.1
  have hQm : ∀ θ', Measurable (fun u => Qf θ' u) := fun θ' => by
    apply Measurable.add
    · exact (MeasurableRkd (M := M) R).comp measurable_prodMk_left
    ·
      apply Measurable.const_mul
      exact ((StronglyMeasurable.integral_kernel_prod_right' (κ := M.transK)
        (f := fun z : (𝒮 × 𝒜) × 𝒮 => M.V0 R θ' γ z.2)
        ((MeasurableV0.All_MeasurableFun_Prob (M := M) h₅ R γ θ').stronglyMeasurable.comp_measurable
          measurable_snd)).measurable).comp measurable_prodMk_left
  have hD := HasFDerivAt.LeNorm.of.All_LeNormFderiv.All_LeNorm.All_Differentiable.All_Measurable.Integrable.All_LeNormFderiv.All_EqIntegral_1.All_Ge_0.All_Differentiable.All_Measurable
    (ν := ReferenceMeasure.measure) (f := fun θ' u => M.prob θ' sₜ u)
    (G := fun θ' u => Qf θ' u) (g := g sₜ)
    (B₀ := |R| + γ * ((1 - γ)⁻¹ * |R|)) (B₁ := γ * C)
    (fun θ' => (h₅ θ').comp (measurable_prodMk_left (x := sₜ))) (h₀ sₜ) (fun θ' u => hStoch.nonneg θ' sₜ u)
    (fun θ' => hStoch.integral_eq_one θ' sₜ) (fun θ' u => hC θ' sₜ u) (hgInt sₜ)
    hQm
    (fun u θ' => (hQ u θ').1) hQb hQ' θ
  have hb : (fun θ' => M.V0 R θ' γ sₜ) =
      fun θ' => ∫ u, M.prob θ' sₜ u * Qf θ' u ∂ReferenceMeasure.measure := by
    funext θ'
    have hB := Vkd.eq.Integral_MulProbQkd.of.In_Ico.All_Measurable_Prob (M := M) h₅ h₄ R θ' sₜ
    have hπi : Integrable (M.prob θ' sₜ) ReferenceMeasure.measure :=
      Integrable.of_integral_ne_zero (by erw [hStoch.integral_eq_one θ' sₜ]; exact one_ne_zero)
    have hπm : Measurable (M.prob θ' sₜ) := (h₅ θ').comp measurable_prodMk_left
    have hr : Integrable (fun u => M.prob θ' sₜ u * M.rkd R sₜ u) ReferenceMeasure.measure :=
      (hπi.mul_const |R|).mono'
        (hπm.mul ((MeasurableRkd (M := M) R).comp measurable_prodMk_left)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [norm_mul]; erw [Real.norm_of_nonneg (hStoch.nonneg θ' sₜ u)]
          exact mul_le_mul_of_nonneg_left (NormRkd.le.Abs_R (M := M) R sₜ u) (hStoch.nonneg θ' sₜ u))
    have hTm : Measurable (fun u => ∫ y, M.V0 R θ' γ y ∂(M.trans (sₜ, u))) :=
      ((StronglyMeasurable.integral_kernel_prod_right' (κ := M.transK)
        (f := fun z : (𝒮 × 𝒜) × 𝒮 => M.V0 R θ' γ z.2)
        ((MeasurableV0.All_MeasurableFun_Prob (M := M) h₅ R γ θ').stronglyMeasurable.comp_measurable
          measurable_snd)).measurable).comp measurable_prodMk_left
    have hv : Integrable (fun u => M.prob θ' sₜ u * ∫ y, M.V0 R θ' γ y ∂(M.trans (sₜ, u)))
        ReferenceMeasure.measure :=
      (hπi.mul_const ((1 - γ)⁻¹ * |R|)).mono' (hπm.mul hTm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          have h := norm_integral_le_of_norm_le_const (μ := M.trans (sₜ, u))
            (Filter.Eventually.of_forall fun y => NormV0.le.MulInvSub1_Abs.In_Ico01 (M := M) h₄ R θ' y)
          rw [norm_mul]; erw [Real.norm_of_nonneg (hStoch.nonneg θ' sₜ u)]
          exact mul_le_mul_of_nonneg_left (by simpa using h) (hStoch.nonneg θ' sₜ u))
    have e : (fun u => M.prob θ' sₜ u * Qf θ' u) =
        fun u => M.prob θ' sₜ u * M.rkd R sₜ u +
          γ * (M.prob θ' sₜ u * ∫ y, M.V0 R θ' γ y ∂(M.trans (sₜ, u))) := by
      funext u
      ring
    rw [hB, e, integral_add hr (hv.const_mul γ), integral_const_mul]
  have hVf : HasFDerivAt (fun θ' => M.V0 R θ' γ sₜ)
      (∫ u, M.prob θ sₜ u • fderiv ℝ (fun θ' => Qf θ' u) θ ∂ReferenceMeasure.measure +
        ∫ u, Qf θ u • fderiv ℝ (fun θ' => M.prob θ' sₜ u) θ ∂ReferenceMeasure.measure) θ := by
    simpa only [hb] using hD.1
  have hπQ : ∫ u, M.prob θ sₜ u • fderiv ℝ (fun θ' => Qf θ' u) θ ∂ReferenceMeasure.measure =
      γ • ∫ u, M.prob θ sₜ u •
        ∫ y, fderiv ℝ (fun θ' => M.V0 R θ' γ y) θ ∂(M.trans (sₜ, u)) ∂ReferenceMeasure.measure := by
    rw [← integral_smul]
    congr 1
    funext u
    rw [(hQ u θ).2, smul_comm]
  rw [hVf.fderiv, hπQ, add_comm]


-- created on 2026-10-07
-- updated on 2026-12-12