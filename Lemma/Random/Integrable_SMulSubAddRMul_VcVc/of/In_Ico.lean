import Lemma.Random.AeNormSub.le.DeltaBound.of.In_Ico
import Lemma.Random.Measurable.Measurable.Measurable.of.All_Eq
import Lemma.Random.MeasurableV0.All_MeasurableFun_Prob
import Instance.Dynamics.PolicyTrajectory
open MeasureTheory ProbabilityTheory Topology PolicyGradient PolicyGradient.Model Random


private lemma delta_meas
  [MeasurableSpace 𝒮] [MeasurableSpace 𝒜]
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
  {V : 𝒮 → ℝ}
-- given
  (h₀ : ∀ t, (· t) = (r t, s t, a t))
  (hV : Measurable V)
  (γ : ℝ)
  (j : ℕ) :
-- imply
  Measurable (fun ω : ℕ → ℝ × 𝒮 × 𝒜 => r j ω + γ * V (s (j + 1) ω) - V (s j ω)) :=
-- proof
  ((Random.Measurable.of.All_Eq.fst h₀ j).add
      ((hV.comp (Random.Measurable.of.All_Eq.snd.fst h₀ (j + 1))).const_mul γ)).sub
    (hV.comp (Random.Measurable.of.All_Eq.snd.fst h₀ j))

/--
`δ[j] • ψ(s[t], a[t])` is integrable under the trajectory model.
-/
@[path]
private lemma main
  [MeasurableSpace 𝒮] [ReferenceMeasure 𝒜]
  [NormedAddCommGroup ℰ]
  [NormedSpace ℝ ℰ]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {γ : ℝ}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
  {ψ : 𝒮 → 𝒜 → ℰ}
-- given
  (h₀ : γ ∈ Set.Ico 0 1)
  (h₁ : ∀ t, (· t) = (r t, s t, a t))
  (hπ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 ↦ M.prob θ z.1 z.2))
  (hψ : StronglyMeasurable (Function.uncurry ψ))
  (hMs : ∃ Ms : ℝ, ∀ y u, ‖ψ y u‖ ≤ Ms)
  (θ : Θ)
  (t j : ℕ) :
-- imply
  let R := M.toStochasticMDP.reward_bdd.choose
  Integrable (fun ω => (r j ω + γ * M.V0 R θ γ (s (j + 1) ω) - M.V0 R θ γ (s j ω)) •
    ψ (s t ω) (a t ω)) (M θ) := by
-- proof
  set R := M.toStochasticMDP.reward_bdd.choose
  have hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1 :=
    M.toStochasticMDP.reward_bdd.choose_spec
  dsimp only
  obtain ⟨Ms, hMs⟩ := hMs
  have hV : Measurable (M.V0 R θ γ) := MeasurableV0.All_MeasurableFun_Prob (M := M) hπ R γ θ
  have hX : Measurable (fun ω : ℕ → ℝ × 𝒮 × 𝒜 => (s t ω, a t ω)) :=
    (Random.Measurable.of.All_Eq.snd.fst h₁ t).prodMk
      (Random.Measurable.of.All_Eq.snd.snd h₁ t)
  refine Integrable.of_bound (C := (3 / (1 - γ) - 1) * |R| * Ms)
    ((delta_meas h₁ hV γ j).stronglyMeasurable.smul
      (hψ.comp_measurable hX)).aestronglyMeasurable ?_
  filter_upwards [AeNormSub.le.DeltaBound.of.In_Ico (M := M) h₀ h₁ θ] with ω h
  rw [norm_smul]
  exact mul_le_mul (h j) (hMs (s t ω) (a t ω)) (norm_nonneg _)
    ((norm_nonneg _).trans (h j))


-- created on 2026-10-06
-- updated on 2026-12-13