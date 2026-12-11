import Lemma.Random.Integral.eq.Integral_Integral_SMul.of.All_Eq_Joint.All_EqWithDensity
import Lemma.Real.SMul_FderivRealFun_LogProb.eq.FderivRealFun_Prob.All_DifferentiableRealFun_Prob
import Class.Dynamics.MarkovDecisionProcess
import Instance.Dynamics.PolicyTrajectory
import Initialize.Tactic.Attr.Basic
open MeasureTheory ProbabilityTheory Topology PolicyGradient PolicyGradient.Model Random


/--
`𝔼[g(s[t], a[t]) • ∇ log π(a[t] | s[t])]
  = ∫ y, (∫ u, g y u • ∇π_θ(u | y) du) ∂law(s[t])`
for a density policy.
Continuous-action counterpart of
`Random.Integral_SMul.eq.Sum_SMul.of.All_Differentiable_Prob`:
rewrite via the continuous `Integral.eq.Sum_Sum_SMul` analogue, then apply
`π • ∇ log π = ∇π`.
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [MeasurableSpace 𝒮] [μ : ReferenceMeasure 𝒜]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
  {C B : ℝ}
-- given
  (θ : Θ)
  (h₀ : ∀ t, (· t) = (r t, s t, a t))
  (h₁ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (g : 𝒮 → 𝒜 → ℝ)
  (hg : StronglyMeasurable (Function.uncurry g))
  (hC : ∀ y u, ‖g y u‖ ≤ C)
  (hφ : StronglyMeasurable
    (fun z : 𝒮 × 𝒜 => fderiv ℝ (fun θ' => Real.log (M.prob θ' z.1 z.2)) θ))
  (hB : ∀ y u, ‖fderiv ℝ (fun θ' => Real.log (M.prob θ' y u)) θ‖ ≤ B)
  (t : ℕ) :
-- imply
  ∫ ω, g (s t ω) (a t ω) • fderiv ℝ (fun θ' => Real.log (M.prob θ' (s t ω) (a t ω))) θ
    ∂(M θ) =
    ∫ y, (∫ u, g y u • fderiv ℝ (fun θ' => M.prob θ' y u) θ ∂μ.measure)
      ∂((M θ).map (s t)) := by
-- proof
  have hφm : StronglyMeasurable
    (Function.uncurry fun y u => g y u •
      fderiv ℝ (fun θ' => Real.log (M.prob θ' y u)) θ) :=
    hg.smul hφ
  have hφC : ∀ y u,
    ‖g y u • fderiv ℝ (fun θ' => Real.log (M.prob θ' y u)) θ‖ ≤ C * B :=
    fun y u => by
      rw [norm_smul]
      exact mul_le_mul (hC y u) (hB y u) (norm_nonneg _) ((norm_nonneg _).trans (hC y u))
  rw [Integral.eq.Integral_Integral_SMul.of.All_Eq_Joint.All_EqWithDensity h₀ hφm hφC θ t]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hassoc : ∀ u,
      M.prob θ y u •
        (g y u • fderiv ℝ (fun θ' => Real.log (M.prob θ' y u)) θ) =
      g y u • fderiv ℝ (fun θ' => M.prob θ' y u) θ :=
    fun u => by
      have hswap :
          M.prob θ y u •
            (g y u • fderiv ℝ (fun θ' => Real.log (M.prob θ' y u)) θ) =
          g y u • (M.prob θ y u •
            fderiv ℝ (fun θ' => Real.log (M.prob θ' y u)) θ) := by
        simp only [smul_smul, mul_comm (M.prob θ y u)]
      rw [hswap,
        Real.SMul_FderivRealFun_LogProb.eq.FderivRealFun_Prob.All_DifferentiableRealFun_Prob
          (M := M) h₁ θ y u]
  simp_rw [hassoc]


-- created on 2026-11-14
-- updated on 2026-12-11