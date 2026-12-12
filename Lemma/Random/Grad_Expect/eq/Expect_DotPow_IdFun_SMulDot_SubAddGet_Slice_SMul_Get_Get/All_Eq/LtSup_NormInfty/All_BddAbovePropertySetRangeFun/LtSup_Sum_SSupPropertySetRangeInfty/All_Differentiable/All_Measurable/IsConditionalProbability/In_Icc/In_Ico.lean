import Lemma.Random.Grad_Expect.eq.Expect_DotPow_IdFun_SMulDotGrad_LogProb.All_Eq.LtInfty.All_IntegrableFun_SSupMeasure.All_BddAboveProperty.LtSup_Integral_SSupInfty.All_Differentiable.All_Measurable.All_Measurable.IsConditionalProbability.In_Icc.In_Ico
import Lemma.Measure.All_Integrable_Measure.GtInftySup_Integral.of.GtInftySup_Sum
open MeasureTheory ProbabilityTheory PolicyGradient PolicyGradient.Model Filter Topology Random Measure Real
open scoped ENNReal.ToRealCoe
set_option maxHeartbeats 800000


/--
Generalized advantage estimation for a finite action alphabet and a general state
(Schulman et al., arXiv 1506.02438). The action reference measure is counting measure,
so `π_θ(· | s)` is a probability mass function: a language-model policy, with a
continuous context as the state and the vocabulary as the action. `∑ u, g s u` is the
action-integral bound of the continuous-action GAE, and `V_θ[t] δ k := M.V θ γ (t + k) (δ k)`.
- [GAE (discrete)](?lemma=Random.Grad_Expect_DotPow_Id.eq.Expect_DotPow_IdFun_SMulDot_SubAddGet_Slice_SMul_Get_Add_1Get_Slice.All_Eq_1.LtSup_NormGrad_Prob.All_DifferentiableRealFun_Prob.IsConditionalProbability.In_Icc01.In_Ico01)
- [GAE (continuous)](?lemma=Random.Grad_Expect.eq.Expect_DotPow_IdFun_SMulDotGrad_LogProb.All_Eq.LtInfty.All_IntegrableFun_SSupMeasure.All_BddAboveProperty.LtSup_Integral_SSupInfty.All_Differentiable.All_Measurable.All_Measurable.IsConditionalProbability.In_Icc.In_Ico)
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [ReferenceMeasure 𝒮] [MeasurableSingletonClass 𝒮] [Countable 𝒮] [Nonempty 𝒮] [StandardBorelSpace 𝒮]
  [CountableMeasure 𝒜] [MeasurableSingletonClass 𝒜] [Fintype 𝒜]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {θ : Θ}
  {γ ℓ R : ℝ}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
-- given
  (h₀ : γ ∈ Set.Ico 0 1)
  (h₁ : ℓ ∈ Set.Icc 0 1)
  (h_factor : M.IsConditionalProbability r s a)
  (hπ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 => M.prob θ z.1 z.2))
  (h₂ : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.prob θ sₜ aₜ))
  (h₃ : sup[sₜ] (∑ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) < ∞)
  (hBdd : ∀ sₜ aₜ, BddAbove (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖))
  (hφ : StronglyMeasurable
    (fun z : 𝒮 × 𝒜 => ∇[θ] Real.log (M.prob θ z.1 z.2)))
  (hMs : sup[y, u] ‖∇[θ] Real.log (M.prob θ y u)‖ < ∞)
  (hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1) :
-- imply
  letI : M.IsPolicyTrajectory r s a := h_factor.htr
  letI : M.AbsContJointAS a s := h_factor.haj
  have : ∀ θ', PSpace (M θ') (AsPathRV.path r) := fun _ =>
    PSpacePiPath.All_PSpacePi (fun t => ⟨(Random.Measurable.of.All_Eq.fst (r := r) (s := s) (a := a) h_factor.htr.stage_eq t).aemeasurable⟩)
  have : PSpace (M θ) (AsPathRV.path s) :=
    PSpacePiPath.All_PSpacePi (fun t => ⟨(Random.Measurable.of.All_Eq.snd.fst (r := r) (s := s) (a := a) h_factor.htr.stage_eq t).aemeasurable⟩)
  have : PSpace (M θ) (AsPathRV.path a) :=
    PSpacePiPath.All_PSpacePi (fun t => ⟨(Random.Measurable.of.All_Eq.snd.snd (r := r) (s := s) (a := a) h_factor.htr.stage_eq t).aemeasurable⟩)
  let : MeasurableSpace Θ := borel Θ
  let V_θ : ℕ → (ℕ → 𝒮) → ℕ → ℝ := (fun t δ k => M.V θ γ (t + k) (δ k))
  ∇[θ] 𝔼[r: M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ r) =
    𝔼[r, s, a : M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ fun t ↦
      (((γ * ℓ) ^ (id : ℕ → ℕ) ⬝ᵥ (r[t:] + γ • V_θ[t + 1] s[t + 1:] - V_θ[t] s[t:])) •
        ∇[θ] (ℙ[M θ](a[t] | s[t]) : ℝ).log)) := by
-- proof
  obtain ⟨Ms, hMsb⟩ := id hMs
  have hInst : ∀ θ' (t : ℕ), SinglePSpace (M θ') (fun ω => (a t ω, s t ω)) := fun θ' t =>
    Model.IsPolicyTrajectory.singlePSpace_as (M := M) (r := r) (s := s) (a := a) θ' t
  have hfac : ∀ (θ' : Θ) (t : ℕ) (sₜ : 𝒮) (aₜ : 𝒜),
      M.prob θ' sₜ aₜ = ((ℙ[M θ'](a[t] = aₜ | s[t] = sₜ) : ℝ)) := by
    intro θ' t sₜ aₜ
    have : SinglePSpace (M θ') (fun ω => (a t ω, s t ω)) := hInst θ' t
    exact h_factor.factor θ' t sₜ aₜ
  have hMsle : ∀ y u, ‖∇[θ] Real.log (M.prob θ y u)‖ ≤ Ms :=
    fun y u => hMsb ⟨(y, u), rfl⟩
  have hVm : ∀ k, Measurable (M.V θ γ k) := fun _ => Measurable.of_discrete
  have hfe : ∀ sₜ aₜ,
      (fun θ => M.prob θ sₜ aₜ) =
        (fun θ => (ℙ[M θ](a[0] = aₜ | s[0] = sₜ) : ℝ)) :=
    fun sₜ aₜ => funext fun θ' => hfac θ' 0 sₜ aₜ
  have hnorm : ∀ sₜ aₜ,
      (fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖) =
        (fun θ => ‖∇[θ] (ℙ[M θ](a[0] = aₜ | s[0] = sₜ) : ℝ)‖) :=
    fun sₜ aₜ => funext fun θ =>
      congrArg (fun φ : Θ → ℝ => ‖gradient φ θ‖) (hfe sₜ aₜ)
  have h₃sum : sup[sₜ] (∑ aₜ, sSup (Set.range fun θ => ‖∇[θ] (ℙ[M θ](a[0] = aₜ | s[0] = sₜ) : ℝ)‖)) < ∞ := by
    have hf :
      (fun sₜ => ∑ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.prob θ sₜ aₜ‖)) =
          (fun sₜ => ∑ aₜ, sSup (Set.range fun θ => ‖∇[θ] (ℙ[M θ](a[0] = aₜ | s[0] = sₜ) : ℝ)‖)) :=
      funext fun sₜ =>
        congrArg (fun f => ∑ aₜ, f aₜ)
          (funext fun aₜ => congrArg (fun f => sSup (Set.range f)) (hnorm sₜ aₜ))
    simpa [hf] using h₃
  have hpack :=
    All_Integrable_Measure.GtInftySup_Integral.of.GtInftySup_Sum
      (g := fun sₜ aₜ => sSup (Set.range fun θ => ‖∇[θ] (ℙ[M θ](a[0] = aₜ | s[0] = sₜ) : ℝ)‖)) h₃sum
  have hIntg := hpack.1
  have h₃int := hpack.2
  have hBddP : ∀ sₜ aₜ, BddAbove (Set.range fun θ => ‖∇[θ] (ℙ[M θ](a[0] = aₜ | s[0] = sₜ) : ℝ)‖) := by
    intro sₜ aₜ
    simpa [hnorm sₜ aₜ] using hBdd sₜ aₜ
  apply Grad_Expect.eq.Expect_DotPow_IdFun_SMulDotGrad_LogProb.All_Eq.LtInfty.All_IntegrableFun_SSupMeasure.All_BddAboveProperty.LtSup_Integral_SSupInfty.All_Differentiable.All_Measurable.All_Measurable.IsConditionalProbability.In_Icc.In_Ico
    (M := M) h₀ h₁ h_factor hπ hVm
    (fun t sb ab =>
      (funext fun θ' => hfac θ' t (sb t) (ab t)) ▸ h₂ (sb t) (ab t))
    h₃int hBddP hIntg hφ ?_ hR
  refine ⟨Ms, ?_⟩
  rintro _ ⟨⟨sb, ab⟩, rfl⟩
  simpa [funext fun θ' =>
    congrArg Real.log (hfac θ' 0 (sb 0) (ab 0))] using
    hMsle (sb 0) (ab 0)


-- created on 2026-11-01
-- updated on 2026-12-12