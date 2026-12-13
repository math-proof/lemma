import Lemma.Random.Map.eq.BindStageK.of.All_Eq_Joint.All_EqWithDensity
import Lemma.Random.EqStageK.All_Eq_1
import Instance.Dynamics.PolicyTrajectory
open MeasureTheory ProbabilityTheory PolicyGradient PolicyGradient.Model Random


/--
Almost surely the reward equals the clamped reward (continuous-action model):
`r[t] =ᵐ fun ω ↦ clip (ω[t]).1 (-R) R`.
-/
@[path]
private lemma main
  [MeasurableSpace 𝒮] [ReferenceMeasure 𝒜]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
-- given
  (h₀ : ∀ t, (· t) = (r t, s t, a t))
  (θ : Θ)
  (t : ℕ) :
-- imply
  let R := M.toStochasticMDP.reward_bdd.choose
  r t =ᵐ[M θ] fun ω ↦ clip (ω t).1 (-R) R := by
-- proof
  set R := M.toStochasticMDP.reward_bdd.choose
  have hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1 :=
    M.toStochasticMDP.reward_bdd.choose_spec
  obtain rfl : r = fun t ω ↦ (ω t).1 := funext₂ fun t ω ↦ (congrArg Prod.fst (congrFun (h₀ t) ω)).symm
  have hs : MeasurableSet {z : ℝ × 𝒮 × 𝒜 | z.1 ∉ Set.Icc (-R) R} :=
    (measurableSet_Icc.compl).preimage measurable_fst
  have h : (M θ).map (fun ω => ω t) {z | z.1 ∉ Set.Icc (-R) R} = 0 := by
    rw [Map.eq.BindStageK.of.All_Eq_Joint.All_EqWithDensity h₀, Measure.bind_apply hs (Kernel.aemeasurable _)]
    apply (lintegral_congr (fun y => EqStageK.All_Eq_1 (M := M) θ y)).trans
      lintegral_zero
  rw [Measure.map_apply (measurable_pi_apply t) hs] at h
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hI
  apply hω
  unfold clip
  rw [max_eq_left hI.1, min_eq_left hI.2]


-- created on 2026-10-20
-- updated on 2026-12-13