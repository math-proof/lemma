import Def.Analysis.Calculus.Gradient.Operators
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Lemma.Kernel.Integral.eq.Integral_Integral.of.Integrable_Bind
import Lemma.Random.Integral.eq.Integral_ArgsIndentedSMul_Integral.All_LeNorm.StronglyMeasurable
import Lemma.Random.Integral.eq.Integral_Integral_SMul.of.All_Eq_Joint.All_EqWithDensity
import Lemma.Random.Integral_SMul.eq.Zero.of.All_Differentiable_Prob.All_Integrable.All_LeNormGrad.All_Eq_Joint.All_EqWithDensity
import Lemma.Random.Map.eq.BindStageK.of.All_Eq_Joint.All_EqWithDensity
import Lemma.Random.Map_Fun.eq.KOTimesMap_Fun
import Lemma.Random.MEq_Clip.of.All_Eq.All_EqWithDensity
import Lemma.Random.MeasurableV0.All_MeasurableFun_Prob
import Lemma.Random.MeasurableFun_Q0.All_Eq_1.All_ArgsIndentedReal_NeArgsIndentedInterPreimageFun_12_Brace_PreimageFun_2.In_Ico01.All_MeasurableFun_Prob
import Lemma.Random.NormV0.le.MulInvSub1_Abs.In_Ico01
import Lemma.Random.NormRkd.le.Abs_R
import Lemma.Random.NormClip.le.Abs_R
import Lemma.Random.MeasurableRkd
import Lemma.Random.All_LeNorm_Abs.of.All_Eq_Joint.All_EqWithDensity
import Class.Dynamics.MarkovDecisionProcess
import Instance.Dynamics.PolicyTrajectory
import Initialize.Tactic.Attr.Basic
open MeasureTheory ProbabilityTheory PolicyGradient PolicyGradient.Model Random Real Kernel
set_option maxHeartbeats 800000


private lemma integral_rkd_smul
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace 𝒮] [ReferenceMeasure 𝒜]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M] {θ : Θ} {Ms : ℝ}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
  {ψ : 𝒮 → 𝒜 → Θ →L[ℝ] ℝ}
  (h₁ : ∀ t, (· t) = (r t, s t, a t))
  (hψ : StronglyMeasurable (Function.uncurry ψ))
  (hMs : ∀ y u, ‖ψ y u‖ ≤ Ms)
  (t : ℕ) :
  let R := M.toStochasticMDP.reward_bdd.choose
  ∫ ω, r t ω • ψ (s t ω) (a t ω) ∂(M θ) =
    ∫ ω, M.rkd R (s t ω) (a t ω) • ψ (s t ω) (a t ω) ∂(M θ) := by
  set R := M.toStochasticMDP.reward_bdd.choose
  have hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1 :=
    M.toStochasticMDP.reward_bdd.choose_spec
  dsimp only
  obtain rfl : s = fun t ω ↦ (ω t).2.1 :=
    funext₂ fun t ω ↦ (congrArg (·.2.1) (congrFun (h₁ t) ω)).symm
  obtain rfl : a = fun t ω ↦ (ω t).2.2 :=
    funext₂ fun t ω ↦ (congrArg (·.2.2) (congrFun (h₁ t) ω)).symm
  obtain rfl : r = fun t ω ↦ (ω t).1 :=
    funext₂ fun t ω ↦ (congrArg Prod.fst (congrFun (h₁ t) ω)).symm
  set r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ := fun t ω ↦ (ω t).1
  set s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮 := fun t ω ↦ (ω t).2.1
  set a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜 := fun t ω ↦ (ω t).2.2
  have h₁' : ∀ t, (· t) = (r t, s t, a t) := fun t => funext fun ω => by
    simp only [r, s, a, JointRandomSymbol]
  have hclip := MEq_Clip.of.All_Eq.All_EqWithDensity (M := M) h₁'  θ t
  have hf : StronglyMeasurable fun z : ℝ × 𝒮 × 𝒜 =>
      clip z.1 (-R) R • ψ z.2.1 z.2.2 :=
    (((measurable_fst.max measurable_const).min measurable_const).stronglyMeasurable).smul
      (hψ.comp_measurable (measurable_snd.fst.prodMk measurable_snd.snd))
  have hCb : ∀ z : ℝ × 𝒮 × 𝒜,
      ‖clip z.1 (-R) R • ψ z.2.1 z.2.2‖ ≤ |R| * Ms :=
    fun z => by
      rw [norm_smul]
      exact mul_le_mul (NormClip.le.Abs_R R z.1) (hMs _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (NormClip.le.Abs_R R z.1))
  have hmap := Map.eq.BindStageK.of.All_Eq_Joint.All_EqWithDensity (M := M) h₁' θ t
  have hInt : Integrable (fun z : ℝ × 𝒮 × 𝒜 =>
      clip z.1 (-R) R • ψ z.2.1 z.2.2)
      (M.stageK θ ∘ₘ (M θ).map (s t)) :=
    Integrable.of_bound hf.aestronglyMeasurable _ (Filter.Eventually.of_forall hCb)
  have hL :
      ∫ ω, r t ω • ψ (s t ω) (a t ω) ∂(M θ) =
        ∫ y, ∫ z, clip z.1 (-R) R • ψ z.2.1 z.2.2 ∂(M.stageK θ y)
          ∂((M θ).map (s t)) := by
    have e₁ := integral_congr_ae <| hclip.mono fun ω h =>
      congrArg (· • ψ (s t ω) (a t ω)) h
    have e₂ := integral_map (μ := M θ) (measurable_pi_apply t).aemeasurable
      (f := fun z : ℝ × 𝒮 × 𝒜 => clip z.1 (-R) R • ψ z.2.1 z.2.2)
      hf.aestronglyMeasurable
    exact e₁.trans (e₂.symm.trans (by rw [hmap, Integral.eq.Integral_Integral.of.Integrable_Bind hInt]))
  have hinner : ∀ y,
      ∫ z, clip z.1 (-R) R • ψ z.2.1 z.2.2 ∂(M.stageK θ y) =
        ∫ u, M.prob θ y u • (M.rkd R y u • ψ y u) ∂ReferenceMeasure.measure := by
    intro y
    have e :=
      Integral.eq.Integral_ArgsIndentedSMul_Integral.All_LeNorm.StronglyMeasurable
        (M := M) hf hCb θ y
    refine e.trans (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
    -- stage integrand at (ρ, y, u) is clip ρ • ψ y u
    change M.prob θ y u •
        ∫ ρ, clip ρ (-R) R • ψ y u ∂(M.reward (y, u)) =
      M.prob θ y u • (M.rkd R y u • ψ y u)
    have hr :
        ∫ ρ, clip ρ (-R) R • ψ y u ∂(M.reward (y, u)) =
          (∫ ρ, clip ρ (-R) R ∂(M.reward (y, u))) • ψ y u :=
      integral_smul_const _ _
    rw [hr]
    rfl
  have hφrkd : StronglyMeasurable
      (Function.uncurry fun y u => M.rkd R y u • ψ y u) :=
    ((MeasurableRkd (M := M) R).stronglyMeasurable).smul hψ
  have hCrkd : ∀ y u, ‖M.rkd R y u • ψ y u‖ ≤ |R| * Ms :=
    fun y u => by
      rw [norm_smul]
      exact mul_le_mul (NormRkd.le.Abs_R (M := M) R y u) (hMs y u) (norm_nonneg _)
        ((norm_nonneg _).trans (NormRkd.le.Abs_R (M := M) R y u))
  refine hL.trans ?_
  simp_rw [hinner]
  exact (Integral.eq.Integral_Integral_SMul.of.All_Eq_Joint.All_EqWithDensity
    (M := M) h₁' hφrkd hCrkd θ t).symm


private lemma integral_Vkd_succ_smul
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮] [ReferenceMeasure 𝒜]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M] {θ : Θ} {γ : ℝ} {Ms BV : ℝ}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
  {ψ : 𝒮 → 𝒜 → Θ →L[ℝ] ℝ}
  {R : ℝ}
  (h₁ : ∀ t, (· t) = (r t, s t, a t))
  (hπ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 => M.prob θ z.1 z.2))
  (hψ : StronglyMeasurable (Function.uncurry ψ))
  (hMs : ∀ y u, ‖ψ y u‖ ≤ Ms)
  (hBV : ∀ x, ‖M.V0 R θ γ x‖ ≤ BV)
  (t : ℕ) :
  ∫ ω, M.V0 R θ γ (s (t + 1) ω) • ψ (s t ω) (a t ω) ∂(M θ) =
    ∫ ω, (∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
      ψ (s t ω) (a t ω) ∂(M θ) := by
  obtain rfl : s = fun t ω ↦ (ω t).2.1 :=
    funext₂ fun t ω ↦ (congrArg (·.2.1) (congrFun (h₁ t) ω)).symm
  obtain rfl : a = fun t ω ↦ (ω t).2.2 :=
    funext₂ fun t ω ↦ (congrArg (·.2.2) (congrFun (h₁ t) ω)).symm
  set s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮 := fun t ω ↦ (ω t).2.1
  set a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜 := fun t ω ↦ (ω t).2.2
  have hmeasV : Measurable (M.V0 R θ γ) :=
    MeasurableV0.All_MeasurableFun_Prob (M := M) hπ R γ θ
  have hf : StronglyMeasurable fun p : (ℝ × 𝒮 × 𝒜) × (ℝ × 𝒮 × 𝒜) =>
      M.V0 R θ γ p.2.2.1 • ψ p.1.2.1 p.1.2.2 :=
    (hmeasV.comp (measurable_snd.snd.fst)).stronglyMeasurable.smul
      (hψ.comp_measurable (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd))
  have hCb : ∀ p : (ℝ × 𝒮 × 𝒜) × (ℝ × 𝒮 × 𝒜),
      ‖M.V0 R θ γ p.2.2.1 • ψ p.1.2.1 p.1.2.2‖ ≤ BV * Ms := by
    intro p
    rw [norm_smul]
    exact mul_le_mul (hBV p.2.2.1) (hMs _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (hBV p.2.2.1))
  have hcomp := Map_Fun.eq.KOTimesMap_Fun (M := M) θ t
  have hInt : Integrable (fun p : (ℝ × 𝒮 × 𝒜) × (ℝ × 𝒮 × 𝒜) =>
      M.V0 R θ γ p.2.2.1 • ψ p.1.2.1 p.1.2.2)
      (((M θ).map (fun ω => ω t)) ⊗ₘ M.K θ) :=
    Integrable.of_bound hf.aestronglyMeasurable _ (Filter.Eventually.of_forall hCb)
  have hL :
      ∫ ω, M.V0 R θ γ ((ω (t + 1)).2.1) • ψ (ω t).2.1 (ω t).2.2 ∂(M θ) =
        ∫ z, (∫ w, M.V0 R θ γ w.2.1 • ψ z.2.1 z.2.2 ∂(M.K θ z))
          ∂((M θ).map (fun ω => ω t)) := by
    have e := integral_map (μ := M θ)
      ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).aemeasurable
      (f := fun p : (ℝ × 𝒮 × 𝒜) × (ℝ × 𝒮 × 𝒜) =>
        M.V0 R θ γ p.2.2.1 • ψ p.1.2.1 p.1.2.2) hf.aestronglyMeasurable
    exact e.symm.trans (by
      rw [hcomp]
      exact ProbabilityTheory.integral_compProd hInt)
  -- s/a are projections
  change ∫ ω, M.V0 R θ γ (s (t + 1) ω) • ψ (s t ω) (a t ω) ∂(M θ) = _
  refine hL.trans ?_
  have hKinner : ∀ z : ℝ × 𝒮 × 𝒜,
      ∫ w, M.V0 R θ γ w.2.1 • ψ z.2.1 z.2.2 ∂(M.K θ z) =
        (∫ y, M.V0 R θ γ y ∂(M.trans z.2)) • ψ z.2.1 z.2.2 := by
    intro z
    have hKz : M.K θ z = M.stageK θ ∘ₘ (M.trans z.2) := by
      unfold Model.K
      rw [Kernel.comp_apply, Kernel.comap_apply]
      simp [Model.transK]
    simp_rw [hKz]
    have hbind : Integrable (fun w : ℝ × 𝒮 × 𝒜 => M.V0 R θ γ w.2.1 • ψ z.2.1 z.2.2)
        (M.stageK θ ∘ₘ (M.trans z.2)) :=
      Integrable.of_bound
        ((hmeasV.comp measurable_snd.fst).stronglyMeasurable.smul
          stronglyMeasurable_const).aestronglyMeasurable (BV * Ms)
        (Filter.Eventually.of_forall fun w => by
          rw [norm_smul]
          exact mul_le_mul (hBV w.2.1) (hMs z.2.1 z.2.2) (norm_nonneg _)
            ((norm_nonneg _).trans (hBV w.2.1)))
    rw [Integral.eq.Integral_Integral.of.Integrable_Bind hbind]
    have hstage : ∀ y,
        ∫ w, M.V0 R θ γ w.2.1 • ψ z.2.1 z.2.2 ∂(M.stageK θ y) =
          M.V0 R θ γ y • ψ z.2.1 z.2.2 := by
      intro y
      have hf' : StronglyMeasurable fun w : ℝ × 𝒮 × 𝒜 =>
          M.V0 R θ γ w.2.1 • ψ z.2.1 z.2.2 :=
        (hmeasV.comp measurable_snd.fst).stronglyMeasurable.smul stronglyMeasurable_const
      have hC' : ∀ w : ℝ × 𝒮 × 𝒜, ‖M.V0 R θ γ w.2.1 • ψ z.2.1 z.2.2‖ ≤ BV * Ms :=
        fun w => by
          rw [norm_smul]
          exact mul_le_mul (hBV w.2.1) (hMs z.2.1 z.2.2) (norm_nonneg _)
            ((norm_nonneg _).trans (hBV w.2.1))
      have e :=
        Integral.eq.Integral_ArgsIndentedSMul_Integral.All_LeNorm.StronglyMeasurable
          (M := M) hf' hC' θ y
      refine e.trans ?_
      have hconst : ∀ u,
          ∫ ρ, M.V0 R θ γ y • ψ z.2.1 z.2.2 ∂((M.reward (y, u) : Measure ℝ)) =
            M.V0 R θ γ y • ψ z.2.1 z.2.2 := fun u => by
        have : IsProbabilityMeasure ((M.reward (y, u) : Measure ℝ)) := inferInstance
        rw [MeasureTheory.integral_const, probReal_univ, one_smul]
      simp_rw [hconst]
      rw [integral_smul_const]; erw [hStoch.integral_eq_one θ y]; rw [one_smul]
    simp_rw [hstage]
    exact integral_smul_const (M.V0 R θ γ) (ψ z.2.1 z.2.2)
  simp_rw [hKinner]
  have hTsm : StronglyMeasurable fun p : 𝒮 × 𝒜 =>
      (∫ y, M.V0 R θ γ y ∂(M.trans p)) • ψ p.1 p.2 :=
    (StronglyMeasurable.integral_kernel_prod_right'
      (κ := M.transK) (f := fun z : (𝒮 × 𝒜) × 𝒮 => M.V0 R θ γ z.2)
      (hmeasV.comp measurable_snd).stronglyMeasurable).smul hψ
  have e := integral_map (μ := (M θ).map (fun ω => ω t))
    (measurable_snd.fst.prodMk measurable_snd.snd).aemeasurable
    (f := fun p : 𝒮 × 𝒜 => (∫ y, M.V0 R θ γ y ∂(M.trans p)) • ψ p.1 p.2)
    hTsm.aestronglyMeasurable
  refine e.symm.trans ?_
  rw [Measure.map_map (measurable_snd.fst.prodMk measurable_snd.snd) (measurable_pi_apply t)]
  exact (integral_map (μ := M θ)
    ((measurable_snd.fst.comp (measurable_pi_apply t)).prodMk
      (measurable_snd.snd.comp (measurable_pi_apply t))).aemeasurable
    (f := fun p : 𝒮 × 𝒜 => (∫ y, M.V0 R θ γ y ∂(M.trans p)) • ψ p.1 p.2)
    hTsm.aestronglyMeasurable)


/--
`∫ Q0(s[t], a[t]) • ∇log π = ∫ (r[t] + γ • V0(s[t+1]) - V0(s[t])) • ∇log π`.
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
  [μ : ReferenceMeasure 𝒜] [MeasurableSingletonClass 𝒜]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {θ : Θ}
  {γ : ℝ}
  {Ms : ℝ}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
-- given
  (h₀ : γ ∈ Set.Ico 0 1)
  (h₁ : ∀ t, (· t) = (r t, s t, a t))
  (hπ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 => M.prob θ z.1 z.2))
  (h₂ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (h₃ : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) μ.measure)
  (hBdd : ∀ sₜ aₜ, BddAbove (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖))
  (hφ : StronglyMeasurable
    (fun z : 𝒮 × 𝒜 => fderiv ℝ (fun θ' => Real.log (M.prob θ' z.1 z.2)) θ))
  (hMs : ∀ y u, ‖fderiv ℝ (fun θ' => Real.log (M.prob θ' y u)) θ‖ ≤ Ms)
  (t : ℕ) :
-- imply
  let R := M.toStochasticMDP.reward_bdd.choose
  ∫ ω, (M.rkd R (s t ω) (a t ω) +
      γ * ∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
      fderiv ℝ (fun θ' => Real.log (M.prob θ' (s t ω) (a t ω))) θ ∂(M θ) =
    ∫ ω, (r t ω + γ * M.V0 R θ γ (s (t + 1) ω) - M.V0 R θ γ (s t ω)) •
      fderiv ℝ (fun θ' => Real.log (M.prob θ' (s t ω) (a t ω))) θ ∂(M θ) := by
-- proof
  set R := M.toStochasticMDP.reward_bdd.choose
  have hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1 :=
    M.toStochasticMDP.reward_bdd.choose_spec
  dsimp only
  classical
  set ψ : 𝒮 → 𝒜 → Θ →L[ℝ] ℝ := fun y u =>
    fderiv ℝ (fun θ' => Real.log (M.prob θ' y u)) θ
  have hψ : StronglyMeasurable (Function.uncurry ψ) := hφ
  have hBV : ∀ x, ‖M.V0 R θ γ x‖ ≤ (1 - γ)⁻¹ * |R| :=
    fun x => NormV0.le.MulInvSub1_Abs.In_Ico01 (M := M) h₀ R θ x
  set BV : ℝ := (1 - γ)⁻¹ * |R|
  have hmeasV : Measurable (M.V0 R θ γ) :=
    MeasurableV0.All_MeasurableFun_Prob (M := M) hπ R γ θ
  have hV0 :
      ∫ ω, M.V0 R θ γ (s t ω) • ψ (s t ω) (a t ω) ∂(M θ) = 0 :=
    Integral_SMul.eq.Zero.of.All_Differentiable_Prob.All_Integrable.All_LeNormGrad.All_Eq_Joint.All_EqWithDensity
      (M := M) (θ := θ) h₁ h₂ h₃ hBdd (M.V0 R θ γ) hmeasV (fun y => by simpa [Real.norm_eq_abs] using hBV y) hφ hMs t
  have hrkd := integral_rkd_smul (M := M) (θ := θ) (Ms := Ms) h₁ hψ hMs t
  have hVsucc := integral_Vkd_succ_smul (M := M) (θ := θ) (γ := γ) (Ms := Ms) (BV := BV)
    h₁ hπ hψ hMs hBV t
  have hIntR : Integrable (fun ω => r t ω • ψ (s t ω) (a t ω)) (M θ) := by
    refine Integrable.of_bound
      (((Random.Measurable.of.All_Eq.fst h₁ t).stronglyMeasurable).smul
        (hψ.comp_measurable
          ((Random.Measurable.of.All_Eq.snd.fst h₁ t).prodMk
            (Random.Measurable.of.All_Eq.snd.snd h₁ t)))).aestronglyMeasurable
      (|R| * Ms) ?_
    filter_upwards [All_LeNorm_Abs.of.All_Eq_Joint.All_EqWithDensity (M := M) h₁  θ] with ω hr
    rw [norm_smul]
    exact mul_le_mul (hr t) (hMs (s t ω) (a t ω)) (norm_nonneg _)
      ((norm_nonneg _).trans (hr t))
  have hIntVsucc : Integrable (fun ω =>
      M.V0 R θ γ (s (t + 1) ω) • ψ (s t ω) (a t ω)) (M θ) :=
    Integrable.of_bound
      ((hmeasV.comp (Random.Measurable.of.All_Eq.snd.fst h₁ (t + 1))).stronglyMeasurable.smul
        (hψ.comp_measurable
          ((Random.Measurable.of.All_Eq.snd.fst h₁ t).prodMk
            (Random.Measurable.of.All_Eq.snd.snd h₁ t)))).aestronglyMeasurable
      (BV * Ms) (Filter.Eventually.of_forall fun ω => by
        rw [norm_smul]
        exact mul_le_mul (hBV (s (t + 1) ω)) (hMs (s t ω) (a t ω)) (norm_nonneg _)
          ((norm_nonneg _).trans (hBV (s (t + 1) ω))))
  have hIntV : Integrable (fun ω => M.V0 R θ γ (s t ω) • ψ (s t ω) (a t ω)) (M θ) :=
    Integrable.of_bound
      ((hmeasV.comp (Random.Measurable.of.All_Eq.snd.fst h₁ t)).stronglyMeasurable.smul
        (hψ.comp_measurable
          ((Random.Measurable.of.All_Eq.snd.fst h₁ t).prodMk
            (Random.Measurable.of.All_Eq.snd.snd h₁ t)))).aestronglyMeasurable
      (BV * Ms) (Filter.Eventually.of_forall fun ω => by
        rw [norm_smul]
        exact mul_le_mul (hBV (s t ω)) (hMs (s t ω) (a t ω)) (norm_nonneg _)
          ((norm_nonneg _).trans (hBV (s t ω))))
  have hIntRkd : Integrable (fun ω => M.rkd R (s t ω) (a t ω) • ψ (s t ω) (a t ω)) (M θ) :=
    Integrable.of_bound
      (((MeasurableRkd (M := M) R).comp
        ((Random.Measurable.of.All_Eq.snd.fst h₁ t).prodMk
          (Random.Measurable.of.All_Eq.snd.snd h₁ t))).stronglyMeasurable.smul
        (hψ.comp_measurable
          ((Random.Measurable.of.All_Eq.snd.fst h₁ t).prodMk
            (Random.Measurable.of.All_Eq.snd.snd h₁ t)))).aestronglyMeasurable
      (|R| * Ms) (Filter.Eventually.of_forall fun ω => by
        rw [norm_smul]
        exact mul_le_mul (NormRkd.le.Abs_R (M := M) R (s t ω) (a t ω))
          (hMs (s t ω) (a t ω)) (norm_nonneg _)
          ((norm_nonneg _).trans (NormRkd.le.Abs_R (M := M) R (s t ω) (a t ω))))
  have hIntT : Integrable (fun ω =>
      (∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) • ψ (s t ω) (a t ω)) (M θ) :=
    Integrable.of_bound
      (((StronglyMeasurable.integral_kernel_prod_right'
          (κ := M.transK) (f := fun z : (𝒮 × 𝒜) × 𝒮 => M.V0 R θ γ z.2)
          (hmeasV.comp measurable_snd).stronglyMeasurable).smul hψ).comp_measurable
        ((Random.Measurable.of.All_Eq.snd.fst h₁ t).prodMk
          (Random.Measurable.of.All_Eq.snd.snd h₁ t))).aestronglyMeasurable
      (BV * Ms) (Filter.Eventually.of_forall fun ω => by
        let μ := (M.trans (s t ω, a t ω) : Measure 𝒮)
        have : IsProbabilityMeasure μ := inferInstance
        have hbound : ‖∫ y, M.V0 R θ γ y ∂μ‖ ≤ BV := by
          refine (norm_integral_le_of_norm_le_const
            (Filter.Eventually.of_forall fun y => hBV y)).trans ?_
          rw [probReal_univ (μ := μ), mul_one]
        rw [norm_smul]
        exact mul_le_mul hbound (hMs (s t ω) (a t ω)) (norm_nonneg _)
          ((norm_nonneg _).trans hbound))
  have hL :
      ∫ ω, (M.rkd R (s t ω) (a t ω) +
          γ * ∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
          ψ (s t ω) (a t ω) ∂(M θ) =
        ∫ ω, M.rkd R (s t ω) (a t ω) • ψ (s t ω) (a t ω) ∂(M θ) +
          γ • ∫ ω, (∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
            ψ (s t ω) (a t ω) ∂(M θ) := by
    have hpt :
        (fun ω => (M.rkd R (s t ω) (a t ω) +
            γ * ∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
            ψ (s t ω) (a t ω)) =
          (fun ω => M.rkd R (s t ω) (a t ω) • ψ (s t ω) (a t ω)) +
            γ • (fun ω => (∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
              ψ (s t ω) (a t ω)) := by
      funext ω
      dsimp only [Pi.add_apply, Pi.smul_apply]
      rw [add_smul, ← mul_smul]
    rw [hpt]
    refine (integral_add hIntRkd (hIntT.smul γ)).trans ?_
    simp only [Pi.smul_apply, integral_smul]
  calc
    _ = ∫ ω, M.rkd R (s t ω) (a t ω) • ψ (s t ω) (a t ω) ∂(M θ) +
          γ • ∫ ω, (∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
            ψ (s t ω) (a t ω) ∂(M θ) := hL
    _ = ∫ ω, r t ω • ψ (s t ω) (a t ω) ∂(M θ) +
          γ • ∫ ω, M.V0 R θ γ (s (t + 1) ω) • ψ (s t ω) (a t ω) ∂(M θ) := by
      rw [← hrkd, ← hVsucc]
    _ = ∫ ω, r t ω • ψ (s t ω) (a t ω) ∂(M θ) +
          γ • ∫ ω, M.V0 R θ γ (s (t + 1) ω) • ψ (s t ω) (a t ω) ∂(M θ) -
          ∫ ω, M.V0 R θ γ (s t ω) • ψ (s t ω) (a t ω) ∂(M θ) := by
      rw [hV0, sub_zero]
    _ = ∫ ω, (r t ω + γ * M.V0 R θ γ (s (t + 1) ω) - M.V0 R θ γ (s t ω)) •
          ψ (s t ω) (a t ω) ∂(M θ) := by
      have hpt :
          (fun ω =>
            (r t ω + γ * M.V0 R θ γ (s (t + 1) ω) - M.V0 R θ γ (s t ω)) •
              ψ (s t ω) (a t ω)) =
            (fun ω => r t ω • ψ (s t ω) (a t ω)) +
              γ • (fun ω => M.V0 R θ γ (s (t + 1) ω) • ψ (s t ω) (a t ω)) -
              fun ω => M.V0 R θ γ (s t ω) • ψ (s t ω) (a t ω) := by
        funext ω
        dsimp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
        -- goal: (rt+γV-V')•ψ = rt•ψ + γ•(V•ψ) - V'•ψ
        refine (sub_smul (r t ω + γ * M.V0 R θ γ (s (t + 1) ω))
            (M.V0 R θ γ (s t ω)) (ψ (s t ω) (a t ω))).trans ?_
        refine congrArg₂ (· - ·) ?_ rfl
        refine (add_smul (r t ω) (γ * M.V0 R θ γ (s (t + 1) ω))
            (ψ (s t ω) (a t ω))).trans ?_
        refine congrArg₂ (· + ·) rfl ?_
        exact mul_smul γ (M.V0 R θ γ (s (t + 1) ω)) (ψ (s t ω) (a t ω))

      refine Eq.symm ?_
      rw [hpt]
      refine (integral_sub (hIntR.add (hIntVsucc.smul γ)) hIntV).trans ?_
      refine congrArg (· - ∫ ω, M.V0 R θ γ (s t ω) • ψ (s t ω) (a t ω) ∂(M θ)) ?_
      refine (integral_add hIntR (hIntVsucc.smul γ)).trans ?_
      simp only [Pi.smul_apply, integral_smul]

-- created on 2026-10-20
-- updated on 2026-12-13
