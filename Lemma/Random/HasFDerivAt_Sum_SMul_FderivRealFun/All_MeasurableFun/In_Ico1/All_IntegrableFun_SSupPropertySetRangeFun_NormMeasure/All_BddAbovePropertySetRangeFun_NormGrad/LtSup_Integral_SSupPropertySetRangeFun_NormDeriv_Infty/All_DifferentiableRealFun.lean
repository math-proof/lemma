import Syntax.Order.Sup
import Mathlib.Analysis.Calculus.SmoothSeries
import Lemma.Random.DifferentiableRealFun.et.All_LeNormMulAdd_1MulCgAbs.All_IntegrableFun_SSupPropertySetRangeFun_NormMeasure.All_BddAbovePropertySetRangeFun_NormGrad.All_LeIntegral_SSupPropertySetRangeFun_NormDeriv_Cg.All_DifferentiableRealFun.All_MeasurableFun
import Lemma.Random.Summable_MulPowWkd.of.In_Ico
open MeasureTheory PolicyGradient Random Set


/--
Derivative of the closed-form state value with continuous states and a density policy: `θ ↦ V0 θ γ x` has derivative
`∑' k, γ ^ k • fderiv ℝ (fun θ ↦ Wkd θ k x) θ`.
Continuous-action counterpart of `Random.HasFDerivAt.of.All_Measurable_Prob.In_Ico.GtInftySup.All_Differentiable_Prob`.
`h₀`, `h₁`: `θ ↦ π_θ(u | x)` is differentiable and its gradient is dominated by `g x u`; `h₂`, `h₃`: `g x` is integrable
over the actions, uniformly in the state (this replaces `|𝒜| * sup ‖∇π‖ < ∞` of the finite-action version);
`h₃`: `(x, u) ↦ π_θ(u | x)` is jointly measurable.
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮] [μ : ReferenceMeasure 𝒜]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {γ : ℝ}
-- given
  (h₀ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (h₁ : sup[sₜ] (∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖) ∂μ.measure) < ∞)
  (hBdd : ∀ sₜ aₜ, BddAbove (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖))
  (hIntg : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) μ.measure)
  (h₂ : γ ∈ Set.Ico 0 1)
  (h₃ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 => M.prob θ z.1 z.2))
  (R : ℝ)
  (sₜ : 𝒮)
  (θ : Θ) :
-- imply
  HasFDerivAt (fun θ => M.V0 R θ γ sₜ) (∑' k, γ ^ k • fderiv ℝ (fun θ => M.Wkd R θ k sₜ) θ) θ := by
-- proof
  obtain ⟨Cg, hCg⟩ := id h₁
  have hg : ∀ sₜ, ∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖) ∂ReferenceMeasure.measure ≤ Cg := by
    intro x
    exact hCg ⟨x, rfl⟩
  have hW := fun k => DifferentiableRealFun.et.All_LeNormMulAdd_1MulCgAbs.All_IntegrableFun_SSupPropertySetRangeFun_NormMeasure.All_BddAbovePropertySetRangeFun_NormGrad.All_LeIntegral_SSupPropertySetRangeFun_NormDeriv_Cg.All_DifferentiableRealFun.All_MeasurableFun (M := M) h₃ h₀ hg hBdd hIntg R k sₜ
  have hEq : (fun θ => M.V0 R θ γ sₜ) = fun θ => ∑' k, γ ^ k * M.Wkd R θ k sₜ := rfl
  rw [hEq]
  have hsum : Summable (fun k : ℕ => γ ^ k * ((k + 1) * (Cg * |R|))) := by
    have h1 : Summable (fun k : ℕ => (k : ℝ) ^ 1 * γ ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa only [Real.norm_of_nonneg h₂.1] using h₂.2)
    exact ((h1.add (summable_geometric_of_lt_one h₂.1 h₂.2)).mul_right (Cg * |R|)).congr fun k => by ring
  have hnorm : ∀ k (θ : Θ), ‖γ ^ k • fderiv ℝ (fun θ => M.Wkd R θ k sₜ) θ‖ ≤
      γ ^ k * ((k + 1) * (Cg * |R|)) := by
    intro k θ
    rw [norm_smul, norm_pow, Real.norm_of_nonneg h₂.1]
    exact mul_le_mul_of_nonneg_left ((hW k).2 θ) (pow_nonneg h₂.1 k)
  apply hasFDerivAt_tsum hsum
    (fun k θ => ((hW k).1 θ).hasFDerivAt.const_mul (γ ^ k))
    hnorm
    (Summable_MulPowWkd.of.In_Ico (M := M) h₂ R θ sₜ) θ


-- created on 2026-10-07
-- updated on 2026-12-11