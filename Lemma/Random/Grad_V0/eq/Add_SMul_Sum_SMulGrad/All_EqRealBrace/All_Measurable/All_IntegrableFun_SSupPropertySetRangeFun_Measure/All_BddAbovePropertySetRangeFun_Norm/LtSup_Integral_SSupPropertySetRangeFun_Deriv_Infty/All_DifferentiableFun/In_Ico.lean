import Lemma.Measure.Grad_V0.eq.AddSMul.All_Eq_WithDensityFun.All_Ge.All_Measurable.All_Measurable.All_IntegrableFun_SSupPropertySetRangeFun_Measure.All_BddAbovePropertySetRangeFun_Norm.LtSup_Integral_SSupPropertySetRangeFun_Deriv_Infty.All_DifferentiableFun.In_Ico
import Syntax.Algebra.BigOperators.Summations
open MeasureTheory PolicyGradient Random Measure


/--
Policy-gradient recursion with a discrete (finite) state space and a continuous action space:
∇V(s[t] = s.bvar[t]) = ∫ u, (rkd + γ * ∫ V0)(s.bvar[t], u) • ∇π(u | s.bvar[t]) du + γ • ∑ s.bvar[t+1], ℙ(s[t+1] = s.bvar[t+1] | s[t] = s.bvar[t]) • ∇V(s[t+1] = s.bvar[t+1]),
the finite-state counterpart of the continuous/continuous
`Measure.Grad_V0.eq.AddSMul.All_Eq_WithDensityFun.All_Ge.All_Measurable.All_Measurable.All_IntegrableFun_SSupPropertySetRangeFun_Measure.All_BddAbovePropertySetRangeFun_Norm.LtSup_Integral_SSupPropertySetRangeFun_Deriv_Infty.All_DifferentiableFun.In_Ico`
versions. It is the corollary of the latter for the counting measure on the finite state space `𝒮` (as in the
discrete version, whose state sums are integrals against `Measure.count`): the next-state integral becomes the finite sum
`∑ s.bvar[t+1]`, and the transition density becomes the transition probability mass function `p x u y = T({y} | x, u)`
(h₄), so `P1kd θ p x y = ∫ u, π_θ(u | x) * T({y} | x, u) du = ℙ(s[t+1] = y | s[t] = x)`.
On a finite state space with measurable singletons every function of the state is measurable, so the hypotheses of the
continuous-state version simplify: joint measurability of the policy becomes measurability in the action (h₃), and the
nonnegativity, measurability and density hypotheses on `p` all follow from h₄.
h₁: θ ↦ π_θ(u | x) is differentiable; h₂, hBdd, hIntg: its gradient is dominated by `g x u`, where `g x` is integrable over
the actions uniformly in the state. `V = V0` is the discounted `Wkd` series, and the action-value is the closed form
`rkd + γ * ∫ V0 ∂T`, so no reachability hypothesis is needed.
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
  (h₂ : sup[sₜ] (∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖) ∂μ.measure) < ∞)
  (hBdd : ∀ sₜ aₜ, BddAbove (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖))
  (hIntg : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) μ.measure)
  (h₃ : ∀ θ x, Measurable (M.prob θ x))
  (h₄ : ∀ x u y, (M.trans (x, u)).toMeasure.real {y} = p x u y)
  (R : ℝ) :
-- imply
  ∇[θ] M.V0 R θ γ («\sf{s}» t) =
    ∫ u, ((M.rkd R («\sf{s}» t) u + γ * ∫ y, M.V0 R θ γ y ∂(M.trans («\sf{s}» t, u))) •
        ∇[θ] M.prob θ («\sf{s}» t) u) ∂μ.measure +
      γ • (∑ «\sf{s}» (t + 1), M.P1kd θ p («\sf{s}» t) («\sf{s}» (t + 1)) • ∇[θ] M.V0 R θ γ («\sf{s}» (t + 1))) := by
-- proof
  let : ReferenceMeasure 𝒮 := ReferenceMeasure.of Measure.count
  have hT : ∀ x u, M.trans (x, u) =
      ReferenceMeasure.measure.withDensity (fun y => ENNReal.ofReal (p x u y)) := by
    intro x u
    show M.trans (x, u) = Measure.count.withDensity fun y => ENNReal.ofReal (p x u y)
    rw [Measure.ext_iff_singleton]
    intro y
    rw [withDensity_apply _ (measurableSet_singleton y), lintegral_singleton, Measure.count_singleton, mul_one, ← h₄,
      ofReal_measureReal]
  have hpMeas : ∀ x, Measurable (fun z : 𝒜 × 𝒮 => p x z.1 z.2) := fun x =>
    measurable_from_prod_countable_left fun y => by
      simp_rw [← h₄]
      exact ((M.transK.measurable_coe (measurableSet_singleton y)).comp measurable_prodMk_left).ennreal_toReal
  have hpNonneg : ∀ x u y, p x u y ≥ 0 := by
    intro x u y
    rw [← h₄]
    simp
  rw [Grad_V0.eq.AddSMul.All_Eq_WithDensityFun.All_Ge.All_Measurable.All_Measurable.All_IntegrableFun_SSupPropertySetRangeFun_Measure.All_BddAbovePropertySetRangeFun_Norm.LtSup_Integral_SSupPropertySetRangeFun_Deriv_Infty.All_DifferentiableFun.In_Ico
    (M := M) (θ := θ) (t := t) («\sf{s}» := «\sf{s}») h₀ h₁ h₂ hBdd hIntg
    (fun θ => measurable_from_prod_countable_right fun x => h₃ θ x) hpMeas hpNonneg hT R]
  congr 2
  apply integral_count


-- created on 2026-10-07
-- updated on 2026-12-11