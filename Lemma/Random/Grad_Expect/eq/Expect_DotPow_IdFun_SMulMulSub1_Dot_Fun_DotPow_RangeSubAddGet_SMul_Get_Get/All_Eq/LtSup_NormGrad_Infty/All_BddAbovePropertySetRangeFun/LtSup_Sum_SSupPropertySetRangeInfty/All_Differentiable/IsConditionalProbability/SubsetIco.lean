import Lemma.Random.Grad_Expect.eq.Expect_Dot_Fun_SMulMulSub1_DotPow_Id_Grad_LogProb_CondGetS.All_Eq.All_Measurable.LtInfty.All_IntegrableFun_SSupMeasure.All_BddAboveProperty.LtSup_Integral_SSupInfty.All_Differentiable.IsConditionalProbability.SubsetIco
import Lemma.Measure.All_Integrable_Measure.GtInftySup_Integral.of.GtInftySup_Sum
open scoped ENNReal.ToRealCoe
open Finset (range)
open MeasureTheory ProbabilityTheory PolicyGradient PolicyGradient.Model Filter Topology Random Measure Real IsPolicyTrajectory
set_option maxHeartbeats 900000


/--
In industry LLM / RLHF training (PPO and related policy-gradient fine-tunes),
GAE is the usual advantage estimator for next-token updates. The state is the
context — a continuous or otherwise general prompt / conversation embedding —
and the action is the next token from a finite vocabulary, so the action
reference measure is counting measure and `π_θ(· | s)` is the model's
next-token probability mass function. With discount `γ` and GAE parameter `λ`
in `[0, 1)`, the gradient of the discounted return equals the expected
GAE-weighted score `∇ log π_θ(a_t | s_t)` on sampled tokens — the identity
production trainers rely on when they backprop through log-probs.
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [CountableMeasure 𝒮] [MeasurableSingletonClass 𝒮] [Countable 𝒮] [Nonempty 𝒮] [StandardBorelSpace 𝒮]
  [CountableMeasure 𝒜] [MeasurableSingletonClass 𝒜] [Fintype 𝒜]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {θ : Θ}
  {γ ℓ R : ℝ}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
-- given
  (h₀ : {γ, ℓ} ⊆ Set.Ico 0 1)
  (h_factor : M.IsConditionalProbability r s a)
  (h₁ : ∀ (t : ℕ) («\sf{s}» : ℕ → 𝒮) («\sf{a}» : ℕ → 𝒜),
    Differentiable ℝ (fun θ => (ℙ[M θ](a[t] = «\sf{a}»[t] | s[t] = «\sf{s}»[t]) : ℝ)))
  (h₂ : sup[x] (∑ u, sSup (Set.range fun θ => ‖∇[θ] (ℙ[M θ](a[0] = u | s[0] = x) : ℝ)‖)) < ∞)
  (hBdd : ∀ x u, BddAbove (Set.range fun θ => ‖∇[θ] (ℙ[M θ](a[0] = u | s[0] = x) : ℝ)‖))
  (hMs : sup[«\sf{s}» : ℕ → 𝒮, «\sf{a}» : ℕ → 𝒜]
    ‖∇[θ] (ℙ[M θ](a[0] = «\sf{a}»[0] | s[0] = «\sf{s}»[0]) : ℝ).log‖ < ∞)
  (hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1) :
-- imply
  have : ∀ θ t, SinglePSpace (M θ) (a t, s t) := fun θ t =>
    h_factor.htr.singlePSpace_as (haj := h_factor.haj) θ t
  have : ∀ θ', PSpace (M θ') (AsPathRV.path r) := fun _ =>
    PSpace_Path.of.All_PSpace (fun t => ⟨(Random.Measurable.of.All_Eq.fst (r := r) (s := s) (a := a) h_factor.htr.stage_eq t).aemeasurable⟩)
  have : PSpace (M θ) (AsPathRV.path s) :=
    PSpace_Path.of.All_PSpace (fun t => ⟨(Random.Measurable.of.All_Eq.snd.fst (r := r) (s := s) (a := a) h_factor.htr.stage_eq t).aemeasurable⟩)
  have : PSpace (M θ) (AsPathRV.path a) :=
    PSpace_Path.of.All_PSpace (fun t => ⟨(Random.Measurable.of.All_Eq.snd.snd (r := r) (s := s) (a := a) h_factor.htr.stage_eq t).aemeasurable⟩)
  let : MeasurableSpace Θ := borel Θ
  let V_θ : ℕ → (ℕ → 𝒮) → ℕ → ℝ := (fun t δ k => M.V θ γ (t + k) (δ k))
  ∇[θ] 𝔼[r: M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ r) =
    𝔼[r, s, a : M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ fun t ↦
      (((1 - ℓ) * ((ℓ ^ (id : ℕ → ℕ)) ⬝ᵥ fun k ↦ (γ ^ range (k + 1)) ⬝ᵥ
        (r[t:] + γ • V_θ[t + 1] s[t + 1:] - V_θ[t] s[t:]))) •
        ∇[θ] (ℙ[M θ](a[t] | s[t]) : ℝ).log)) := by
-- proof
  have hpack :=
    All_Integrable_Measure.GtInftySup_Integral.of.GtInftySup_Sum
      (g := fun x u => sSup (Set.range fun θ => ‖∇[θ] (ℙ[M θ](a[0] = u | s[0] = x) : ℝ)‖)) h₂
  have hIntg := hpack.1
  have h₂dens := hpack.2
  have hφ : StronglyMeasurable
    (fun ((s0, a0) : 𝒮 × 𝒜) => ∇[θ] (ℙ[M θ](a[0] = a0 | s[0] = s0) : ℝ).log) :=
    StronglyMeasurable.of_discrete
  exact Grad_Expect.eq.Expect_Dot_Fun_SMulMulSub1_DotPow_Id_Grad_LogProb_CondGetS.All_Eq.All_Measurable.LtInfty.All_IntegrableFun_SSupMeasure.All_BddAboveProperty.LtSup_Integral_SSupInfty.All_Differentiable.IsConditionalProbability.SubsetIco
    h₀ h_factor h₁ h₂dens hBdd hIntg hφ hMs (fun _ => Measurable.of_discrete) hR


-- created on 2026-11-02
-- updated on 2026-12-11