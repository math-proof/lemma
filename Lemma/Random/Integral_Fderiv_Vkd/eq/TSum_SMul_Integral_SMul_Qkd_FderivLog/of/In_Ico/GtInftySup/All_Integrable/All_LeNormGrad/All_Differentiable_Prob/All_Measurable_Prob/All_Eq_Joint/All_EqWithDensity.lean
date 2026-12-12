import Def.Analysis.Calculus.Gradient.Operators
import Lemma.Random.Integral_Fderiv_Vkd.eq.Add_SMul_Integral_SMul_FderivLog.of.All_Eq_Joint.All_EqWithDensity
import Lemma.Random.NormQ0.le.Add_Mul_MulInvSub1_Abs.All_Eq_1.Ne_0.In_Ico01
import Lemma.Random.Map.eq.Init.of.All_Eq_Joint.All_EqWithDensity
import Lemma.Random.Sup_NormGrad_V0.lt.Infty.All_MeasurableFun_Prob.In_Ico01.All_IntegrableFun_SSupPropertySetRangeFun_NormGrad_Prob.All_BddAbovePropertySetRangeFun_NormGrad_Prob.LtSup_Integral_SSupPropertySetRangeFun_Norm_Deriv_Infty.All_DifferentiableRealFun_Prob
import Lemma.Real.Eq_0.Lim.of.LtAbs.GtInftySup
import Lemma.Random.MeasurableFun_Q0.All_Eq_1.All_ArgsIndentedReal_NeArgsIndentedInterPreimageFun_12_Brace_PreimageFun_2.In_Ico01.All_MeasurableFun_Prob
import Lemma.Random.NormV0.le.MulInvSub1_Abs.In_Ico01
import Lemma.Random.NormRkd.le.Abs_R
import Lemma.Random.Measurable.Measurable.Measurable.of.All_Eq
import Class.Dynamics.MarkovDecisionProcess
import Instance.Dynamics.PolicyTrajectory
import Initialize.Tactic.Attr.Basic
open MeasureTheory ProbabilityTheory Topology PolicyGradient PolicyGradient.Model Filter Random Real
set_option maxHeartbeats 800000


/--
Finite-horizon policy-gradient unroll under the continuous path law.
-/
private lemma finite
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
  [ReferenceMeasure 𝒜] [MeasurableSingletonClass 𝒜]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {θ : Θ}
  {γ : ℝ}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
  {R : ℝ}
  (h₀ : γ ∈ Set.Ico 0 1)
  (h₁ : ∀ t, (· t) = (r t, s t, a t))
  (hπ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 => M.prob θ z.1 z.2))
  (h₂ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (h₃ : sup[sₜ] (∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖) ∂ReferenceMeasure.measure) < ∞)
  (hBdd : ∀ sₜ aₜ, BddAbove (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖))
  (hIntg : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) ReferenceMeasure.measure)
  (hφ : StronglyMeasurable
    (fun z : 𝒮 × 𝒜 => fderiv ℝ (fun θ' => Real.log (M.prob θ' z.1 z.2)) θ))
  (hMs : sup[y, u] ‖fderiv ℝ (fun θ' => Real.log (M.prob θ' y u)) θ‖ < ∞)
  (n : ℕ) :
  ∫ x, fderiv ℝ (fun θ => M.V0 R θ γ x) θ ∂((M θ).map (s 0)) =
    (∑ t < n, γ ^ t • ∫ ω, (M.rkd R (s t ω) (a t ω) + γ * ∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
        fderiv ℝ (fun θ' => Real.log (M.prob θ' (s t ω) (a t ω))) θ ∂(M θ)) +
      γ ^ n • ∫ x, fderiv ℝ (fun θ => M.V0 R θ γ x) θ ∂((M θ).map (s n)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hstep :=
      Integral_Fderiv_Vkd.eq.Add_SMul_Integral_SMul_FderivLog.of.All_Eq_Joint.All_EqWithDensity
        (M := M) h₀ h₁ hπ h₂ h₃ hBdd hIntg hφ hMs R n
    calc
      _ = (∑ t < n, γ ^ t • ∫ ω, (M.rkd R (s t ω) (a t ω) + γ * ∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
            fderiv ℝ (fun θ' => Real.log (M.prob θ' (s t ω) (a t ω))) θ ∂(M θ)) +
          γ ^ n • ∫ x, fderiv ℝ (fun θ => M.V0 R θ γ x) θ ∂((M θ).map (s n)) := ih
      _ = (∑ t < n, γ ^ t • ∫ ω, (M.rkd R (s t ω) (a t ω) + γ * ∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
            fderiv ℝ (fun θ' => Real.log (M.prob θ' (s t ω) (a t ω))) θ ∂(M θ)) +
          γ ^ n • (∫ ω, (M.rkd R (s n ω) (a n ω) + γ * ∫ y, M.V0 R θ γ y ∂(M.trans (s n ω, a n ω))) •
            fderiv ℝ (fun θ' => Real.log (M.prob θ' (s n ω) (a n ω))) θ ∂(M θ) +
            γ • ∫ x, fderiv ℝ (fun θ => M.V0 R θ γ x) θ ∂((M θ).map (s (n + 1)))) := by
        rw [hstep]
      _ = (∑ t < (n + 1), γ ^ t • ∫ ω, (M.rkd R (s t ω) (a t ω) + γ * ∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
            fderiv ℝ (fun θ' => Real.log (M.prob θ' (s t ω) (a t ω))) θ ∂(M θ)) +
          γ ^ (n + 1) • ∫ x, fderiv ℝ (fun θ => M.V0 R θ γ x) θ ∂((M θ).map (s (n + 1))) := by
        simp only [Nat.Iio_eq_range, Finset.sum_range_succ, smul_add, smul_smul, pow_succ]
        abel

/--
Infinite-horizon policy-gradient identity: path integral of `∇V0` at `init` equals the
discounted Q-score series.
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
  [μ : ReferenceMeasure 𝒜] [MeasurableSingletonClass 𝒜]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {θ : Θ}
  {γ : ℝ}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
-- given
  (h₀ : γ ∈ Set.Ico 0 1)
  (h₁ : ∀ t, (· t) = (r t, s t, a t))
  (hπ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 => M.prob θ z.1 z.2))
  (h₂ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (h₃ : sup[sₜ] (∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖) ∂μ.measure) < ∞)
  (hBdd : ∀ sₜ aₜ, BddAbove (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖))
  (hIntg : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) μ.measure)
  (hφ : StronglyMeasurable
    (fun z : 𝒮 × 𝒜 => fderiv ℝ (fun θ' => Real.log (M.prob θ' z.1 z.2)) θ))
  (hMs : sup[y, u] ‖fderiv ℝ (fun θ' => Real.log (M.prob θ' y u)) θ‖ < ∞)
  (R : ℝ) :
-- imply
  ∫ x, fderiv ℝ (fun θ => M.V0 R θ γ x) θ ∂(M.init : Measure _) =
    ∑' t, γ ^ t • ∫ ω, (M.rkd R (s t ω) (a t ω) + γ * ∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
      fderiv ℝ (fun θ' => Real.log (M.prob θ' (s t ω) (a t ω))) θ ∂(M θ) := by
-- proof
  have h₃grad := h₃
  obtain ⟨Ms, hMsb⟩ := id hMs
  have hMsle : ∀ y u, ‖fderiv ℝ (fun θ' => Real.log (M.prob θ' y u)) θ‖ ≤ Ms :=
    fun y u => hMsb ⟨(y, u), rfl⟩
  classical
  obtain ⟨C, hC⟩ :=
    Random.Sup_NormGrad_V0.lt.Infty.All_MeasurableFun_Prob.In_Ico01.All_IntegrableFun_SSupPropertySetRangeFun_NormGrad_Prob.All_BddAbovePropertySetRangeFun_NormGrad_Prob.LtSup_Integral_SSupPropertySetRangeFun_Norm_Deriv_Infty.All_DifferentiableRealFun_Prob
      (M := M) h₂ h₃grad hBdd hIntg h₀ hπ R
  have hCb : ∀ y, ‖fderiv ℝ (fun θ => M.V0 R θ γ y) θ‖ ≤ C := fun y => by
    have h := hC ⟨(θ, y), rfl⟩
    simpa [gradient, LinearIsometryEquiv.norm_map] using h
  have hinit := Map.eq.Init.of.All_Eq_Joint.All_EqWithDensity (M := M) h₁ θ
  set BQ : ℝ := |R| + γ * ((1 - γ)⁻¹ * |R|)
  have hQb : ∀ x u, ‖(M.rkd R x u + γ * ∫ y, M.V0 R θ γ y ∂(M.trans (x, u)))‖ ≤ BQ :=
    fun x u => by
      refine (norm_add_le _ _).trans ?_
      refine add_le_add (NormRkd.le.Abs_R (M := M) R x u) ?_
      rw [norm_mul, Real.norm_of_nonneg h₀.1]
      exact mul_le_mul_of_nonneg_left
        ((norm_integral_le_of_norm_le_const
          (Filter.Eventually.of_forall fun y =>
            NormV0.le.MulInvSub1_Abs.In_Ico01 (M := M) h₀ R θ y)).trans_eq (by simp))
        h₀.1
  have hscore_bd : ∀ t,
    ‖∫ ω, (M.rkd R (s t ω) (a t ω) + γ * ∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
        fderiv ℝ (fun θ' => Real.log (M.prob θ' (s t ω) (a t ω))) θ ∂(M θ)‖ ≤
        BQ * Ms := fun t => by
    have : IsProbabilityMeasure (M θ) := inferInstance
    refine (norm_integral_le_of_norm_le_const (μ := M θ)
      (Filter.Eventually.of_forall fun ω => by
        rw [norm_smul]
        exact mul_le_mul (hQb (s t ω) (a t ω)) (hMsle (s t ω) (a t ω)) (norm_nonneg _)
          ((norm_nonneg _).trans (hQb (s t ω) (a t ω))))).trans_eq (by simp)
  have hsum :
    Summable fun t => γ ^ t • ∫ ω, (M.rkd R (s t ω) (a t ω) + γ * ∫ y, M.V0 R θ γ y ∂(M.trans (s t ω, a t ω))) •
        fderiv ℝ (fun θ' => Real.log (M.prob θ' (s t ω) (a t ω))) θ ∂(M θ) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one h₀.1 h₀.2).mul_right (BQ * Ms)) fun t => ?_
    rw [norm_smul, norm_pow, Real.norm_of_nonneg h₀.1]
    exact mul_le_mul_of_nonneg_left (hscore_bd t) (pow_nonneg h₀.1 t)
  have hrem : Tendsto
    (fun n => γ ^ n • ∫ x, fderiv ℝ (fun θ => M.V0 R θ γ x) θ ∂((M θ).map (s n)))
      atTop (𝓝 0) := by
    have hγ : |γ| < 1 := (abs_of_nonneg h₀.1).symm ▸ h₀.2
    have hbd : ∀ n, ‖∫ x, fderiv ℝ (fun θ => M.V0 R θ γ x) θ ∂((M θ).map (s n))‖ ≤ C :=
      fun n => by
        have : IsProbabilityMeasure ((M θ).map (s n)) := inferInstance
        exact (norm_integral_le_of_norm_le_const
          (Filter.Eventually.of_forall hCb)).trans_eq (by simp)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (Eq_0.Lim.of.LtAbs.GtInftySup hγ
      ⟨C, by rintro _ ⟨n, rfl⟩; exact (abs_norm _).trans_le (hbd n)⟩).congr fun n => ?_
    rw [norm_smul, norm_pow, Real.norm_of_nonneg h₀.1]
  have hfin := fun n =>
    finite (M := M) (R := R) h₀ h₁ hπ h₂ h₃ hBdd hIntg hφ hMs n
  refine tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n => ?_)
    ((hsum.hasSum.tendsto_sum_nat.add hrem).trans (by rw [add_zero]))
  rw [hinit.symm, hfin n, Nat.Iio_eq_range, add_comm]


-- created on 2026-10-20
-- updated on 2026-12-12