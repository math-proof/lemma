import Lemma.Random.MEq_V.of.In_Ico.All_Eq.All_EqWithDensity
open MeasureTheory ProbabilityTheory PolicyGradient PolicyGradient.Model Random


/--
On an atom of positive mass (`ℙ(s[t] = x) ≠ 0`): the observation form of the
state value agrees with the discounted `Wkd` series,
`V θ γ t x = V0 θ γ x`. When the state space is not discrete this may fail
at a particular `x` with `ℙ(s[t] = x) = 0`; the almost-everywhere form is
[V =ᵐ V0](?lemma=Random.MEq_V.of.In_Ico.All_Eq.All_EqWithDensity).
-/
@[path]
private lemma main
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
  [ReferenceMeasure 𝒜]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {γ : ℝ}
  {θ : Θ}
  {t : ℕ}
  {sₜ : 𝒮}
-- given
  (h₀ : γ ∈ Set.Ico 0 1)
  (hP : (M θ).real ((fun ω : ℕ → ℝ × 𝒮 × 𝒜 => (ω t).2.1) ⁻¹' {sₜ}) ≠ 0) :
-- imply
  let R := M.toStochasticMDP.reward_bdd.choose
  M.V θ γ t sₜ = M.V0 R θ γ sₜ := by
-- proof
  set R := M.toStochasticMDP.reward_bdd.choose
  have hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1 :=
    M.toStochasticMDP.reward_bdd.choose_spec
  dsimp only
  let r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ := fun t ω => (ω t).1
  let s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮 := fun t ω => (ω t).2.1
  let a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜 := fun t ω => (ω t).2.2
  have h₁ : ∀ t, (· t) = (r t, s t, a t) := fun t => funext fun ω => rfl
  have hπ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 => M.prob θ z.1 z.2) :=
    fun θ => (inferInstance : StochasticPolicy M.toPolicy).measurable_π θ
  have hs : Measurable (s t) := Random.Measurable.of.All_Eq.snd.fst h₁ t
  have hset : MeasurableSet (s t ⁻¹' ({sₜ} : Set 𝒮)) :=
    hs (measurableSet_singleton sₜ)
  have hpos : (M θ) (s t ⁻¹' ({sₜ} : Set 𝒮)) ≠ 0 := by
    intro hz
    exact hP (by simpa [Measure.real] using congrArg ENNReal.toReal hz)
  have hae :=
    MEq_V.of.In_Ico.All_Eq.All_EqWithDensity (M := M) h₀ h₁ hπ θ t
  have hnull : (M θ) {ω | M.V θ γ t (s t ω) ≠ M.V0 R θ γ (s t ω)} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff, R] using hae
  by_contra hne
  apply hpos
  apply measure_mono_null _ hnull
  intro ω hω heq
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
  rw [hω] at heq
  exact hne heq


-- created on 2026-11-12
-- updated on 2026-12-13