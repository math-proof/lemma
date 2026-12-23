import Lemma.Random.Grad_V0.eq.Add_SMul_Integral_SMulProb.All_IntegrableFun_SSupRangeFun_NormGrad_Prob.All_LtSup_NormGrad_Prob.LtSup_Integral_SSupRangeFun_Norm_DerivMeasure_Infty.All_DifferentiableRealFun_Prob.In_Ico01
import Syntax.Algebra.BigOperators.Summations
open MeasureTheory PolicyGradient Random Measure


/--
For finitely many states, the Bellman gradient recursion sums the next-state
gradients weighted by their transition probabilities under the policy.
The transition mass at each state gives the corresponding density for
counting measure. Finiteness makes the integrals of the gradient envelope
uniformly bounded over states.
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮] [Fintype 𝒮]
  [μ : ReferenceMeasure 𝒜] [MeasurableSingletonClass 𝒜]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {θ : Θ}
  {γ : ℝ}
  {t : ℕ}
  {«\sf{s}» : ℕ → 𝒮}
  {p : 𝒮 → 𝒜 → 𝒮 → ℝ}
-- given
  (h₀ : γ ∈ Set.Ico 0 1)
  (h₁ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (h₂ : ∀ sₜ aₜ, sup[θ] ‖∇[θ] M.prob θ sₜ aₜ‖ < ∞)
  (h₃ : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) μ.measure)
  (h₄ : ∀ x u y, (M.trans (x, u)).toMeasure.real {y} = p x u y) :
-- imply
  let R := Classical.choose M.toStochasticMDP.reward_bdd
  ∇[θ] M.V0 R θ γ («\sf{s}» t) =
    ∫ u, ((M.rkd R («\sf{s}» t) u + γ * ∫ y, M.V0 R θ γ y ∂(M.trans («\sf{s}» t, u))) •
        ∇[θ] M.prob θ («\sf{s}» t) u) ∂μ.measure + γ • (∑ «\sf{s}» (t + 1), M.P1kd θ p («\sf{s}» t) («\sf{s}» (t + 1)) • ∇[θ] M.V0 R θ γ («\sf{s}» (t + 1))) := by
-- proof
  intro R
  let sₜ := «\sf{s}» t
  have hπm : Measurable (M.prob θ sₜ) :=
    ((inferInstance : StochasticPolicy M.toPolicy).measurable_π θ).comp measurable_prodMk_left
  have hπ : Integrable (M.prob θ sₜ) μ.measure := by
    apply Integrable.of_integral_ne_zero
    simp only [(inferInstance : StochasticPolicy M.toPolicy).integral_eq_one θ sₜ, ne_eq, one_ne_zero, not_false_eq_true]
  have hp (y : 𝒮) : Measurable (fun u => p sₜ u y) := by
    simp_rw [← h₄]
    exact ((M.transK.measurable_coe (measurableSet_singleton y)).comp measurable_prodMk_left).ennreal_toReal
  have hweight (y : 𝒮) : Integrable (fun u => M.prob θ sₜ u * p sₜ u y) μ.measure := by
    apply hπ.mono' (hπm.mul (hp y)).aestronglyMeasurable
    filter_upwards [] with u
    have hprob := (inferInstance : StochasticPolicy M.toPolicy).nonneg θ sₜ u
    change ‖M.prob θ sₜ u * p sₜ u y‖ ≤ M.prob θ sₜ u
    rw [norm_mul, Real.norm_of_nonneg hprob, ← h₄, Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right hprob measureReal_le_one
  have hinner (u : 𝒜) :
    ∫ y, ∇[θ] M.V0 R θ γ y ∂(M.trans (sₜ, u)) =
        ∑ y, p sₜ u y • ∇[θ] M.V0 R θ γ y := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [h₄]
  have hnext :
    (∫ u, M.prob θ sₜ u • (∫ y, ∇[θ] M.V0 R θ γ y ∂(M.trans (sₜ, u))) ∂μ.measure) =
        ∑ y, M.P1kd θ p sₜ y • ∇[θ] M.V0 R θ γ y := by
    simp_rw [hinner, Finset.smul_sum, smul_smul]
    rw [integral_finsetSum Finset.univ (fun y _ => (hweight y).smul_const _)]
    simp only [integral_smul_const, Model.P1kd]
  rw [Grad_V0.eq.Add_SMul_Integral_SMulProb.All_IntegrableFun_SSupRangeFun_NormGrad_Prob.All_LtSup_NormGrad_Prob.LtSup_Integral_SSupRangeFun_Norm_DerivMeasure_Infty.All_DifferentiableRealFun_Prob.In_Ico01
    (M := M) (θ := θ) (t := t) («\sf{s}» := «\sf{s}») h₀ h₁ (Set.finite_range _).bddAbove h₂ h₃, hnext]


-- created on 2026-10-07
-- updated on 2026-12-23