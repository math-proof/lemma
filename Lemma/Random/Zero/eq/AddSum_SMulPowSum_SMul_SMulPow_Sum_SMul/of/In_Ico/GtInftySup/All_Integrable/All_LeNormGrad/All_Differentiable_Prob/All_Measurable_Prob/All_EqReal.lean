import Lemma.Random.Grad_V0.eq.Add_SMul_Sum_SMulGrad.All_EqRealBrace.All_Measurable.All_IntegrableFun_SSupPropertySetRangeFun_Measure.All_BddAbovePropertySetRangeFun_Norm.LtSup_Integral_SSupPropertySetRangeFun_Deriv_Infty.All_DifferentiableFun.In_Ico
import Lemma.Random.Pnkd0.eq.Eq
import Lemma.Random.Pnkd.eq.Sum_Mul_P1kd.All_EqRealToMeasure_Brace
open MeasureTheory ProbabilityTheory PolicyGradient PolicyGradient.Model Random


/--
Iterating the finite-state Bellman gradient recursion gives a discounted sum
of expected policy-gradient contributions and a remaining value gradient
weighted by the state distribution after the last step.
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮] [Fintype 𝒮]
  [ReferenceMeasure 𝒜] [MeasurableSingletonClass 𝒜] [DecidableEq 𝒮]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {θ : Θ}
  {γ : ℝ}
  {p : 𝒮 → 𝒜 → 𝒮 → ℝ}
-- given
  (h₀ : γ ∈ Set.Ico 0 1)
  (h₁ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (h₂ : ∀ sₜ aₜ, sup[θ] ‖∇[θ] M.prob θ sₜ aₜ‖ < ∞)
  (h₃ : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) ReferenceMeasure.measure)
  (h₄ : ∀ x u y, (M.trans (x, u)).toMeasure.real {y} = p x u y)
  (n : ℕ)
  (sₜ : 𝒮) :
-- imply
  let R := Classical.choose M.toStochasticMDP.reward_bdd
  let S :=
    ∑ t < n,
      γ ^ t • ∑ y, M.Pnkd θ t sₜ y •
        ∫ u, ((M.rkd R y u + γ * ∫ y', M.V0 R θ γ y' ∂(M.trans (y, u))) •
          ∇[θ] M.prob θ y u) ∂ReferenceMeasure.measure
  ∇[θ] M.V0 R θ γ sₜ = S + γ ^ n • ∑ y, M.Pnkd θ n sₜ y • ∇[θ] M.V0 R θ γ y := by
-- proof
  intro R
  induction n with
  | zero =>
    dsimp only
    simp [Pnkd0.eq.Eq, pow_zero, one_smul]
  | succ n ih =>
    simp only [Nat.Iio_eq_range] at ih ⊢
    have hBell : ∀ y,
        ∇[θ] M.V0 R θ γ y =
          ∫ u, ((M.rkd R y u + γ * ∫ y', M.V0 R θ γ y' ∂(M.trans (y, u))) •
              ∇[θ] M.prob θ y u) ∂ReferenceMeasure.measure + γ • ∑ z, M.P1kd θ p y z • ∇[θ] M.V0 R θ γ z := by
      intro y
      exact
        Grad_V0.eq.Add_SMul_Sum_SMulGrad.All_EqRealBrace.All_Measurable.All_IntegrableFun_SSupPropertySetRangeFun_Measure.All_BddAbovePropertySetRangeFun_Norm.LtSup_Integral_SSupPropertySetRangeFun_Deriv_Infty.All_DifferentiableFun.In_Ico
          (M := M) (θ := θ) (t := 0) («\sf{s}» := fun _ => y) h₀ h₁ h₂ h₃ h₄
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    rw [Finset.sum_congr rfl fun y _ => congrArg (fun v => M.Pnkd θ n sₜ y • v) (hBell y)]
    simp_rw [smul_add, Finset.sum_add_distrib, smul_add]
    congr 1
    calc
      _ = γ ^ n • ∑ y, γ • (M.Pnkd θ n sₜ y • ∑ z, M.P1kd θ p y z • ∇[θ] M.V0 R θ γ z) := by
        refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
        exact smul_comm (M.Pnkd θ n sₜ y) γ _
      _ = γ ^ n • γ • ∑ y, M.Pnkd θ n sₜ y • ∑ z, M.P1kd θ p y z • ∇[θ] M.V0 R θ γ z := by
        rw [← Finset.smul_sum]
      _ = (γ ^ n * γ) • ∑ y, M.Pnkd θ n sₜ y • ∑ z, M.P1kd θ p y z • ∇[θ] M.V0 R θ γ z := by
        rw [← mul_smul]
      _ = γ ^ (n + 1) • ∑ y, M.Pnkd θ n sₜ y • ∑ z, M.P1kd θ p y z • ∇[θ] M.V0 R θ γ z := by
        have hpow : γ ^ n * γ = γ ^ (n + 1) := by
          rw [mul_comm, pow_succ']
        rw [hpow]
      _ = γ ^ (n + 1) • ∑ y, ∑ z, (M.Pnkd θ n sₜ y * M.P1kd θ p y z) • ∇[θ] M.V0 R θ γ z := by
        refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
        simp [Finset.smul_sum, smul_smul]
      _ = γ ^ (n + 1) • ∑ z, ∑ y, (M.Pnkd θ n sₜ y * M.P1kd θ p y z) • ∇[θ] M.V0 R θ γ z := by
        rw [Finset.sum_comm]
      _ = γ ^ (n + 1) • ∑ z, (∑ y, M.Pnkd θ n sₜ y * M.P1kd θ p y z) • ∇[θ] M.V0 R θ γ z := by
        refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
        rw [← Finset.sum_smul]
      _ = γ ^ (n + 1) • ∑ z, M.Pnkd θ (n + 1) sₜ z • ∇[θ] M.V0 R θ γ z := by
        refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
        rw [← Pnkd.eq.Sum_Mul_P1kd.All_EqRealToMeasure_Brace (M := M) h₄ θ n sₜ z]


-- created on 2023-03-30
-- updated on 2026-12-23