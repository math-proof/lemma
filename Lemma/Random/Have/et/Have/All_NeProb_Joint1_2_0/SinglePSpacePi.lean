import Lemma.Random.All_EqIntegral.SinglePSpacePi
import Lemma.Random.Map.eq.WithDensityProb
open Random MeasureTheory


/--
attribute generated:
- [path](?lemma=Random.Have.et.Have.All_NeProb_Joint1_2_0.SinglePSpacePi)
- [And.left](?lemma=Random.All_NeProb_0.of.All_Ne0ProbJoint.fst)
- [And.right](?lemma=Random.All_NeProb_0.of.All_Ne0ProbJoint.snd)
-/
@[path, And.left, And.right]
private lemma main
  [MeasurableSpace Ω]
  [μ : ReferenceMeasure α] [ReferenceMeasure β]
  {π : Measure Ω} {x : Ω → α} {y : Ω → β}
-- given
  (h₀ : SinglePSpace π (x, y))
  (h₁ : ∀ᵐ z ∂(μ.measure.prod (ReferenceMeasure.measure : Measure β)), ℙ[π](x = z.1 ∧ y = z.2) ≠ 0) :
-- imply
  have := SinglePSpace.of.SinglePSpace.fst h₀
  have := SinglePSpace.of.SinglePSpace.snd h₀
  (∀ᵐ «\sf{x}» ∂μ.measure, ℙ[π](x = «\sf{x}») ≠ 0) ∧
  (∀ᵐ «\sf{y}» ∂(ReferenceMeasure.measure : Measure β), ℙ[π](y = «\sf{y}») ≠ 0) := by
-- proof
  extract_lets hP_x hP_y
  let μ : Measure α := ReferenceMeasure.measure
  let ν : Measure β := ReferenceMeasure.measure
  have hpj : Measurable (π.prob (x, y)) := Measure.measurable_rnDeriv _ _
  -- Decompose product a.e. hypothesis into nested forms
  have hae_x : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, π.prob (x, y) (a, b) ≠ 0 :=
    Measure.ae_ae_of_ae_prod h₁
  have hae_y : ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, π.prob (x, y) (a, b) ≠ 0 := by
    have hprod : ∀ᵐ z ∂(μ.prod ν), π.prob (x, y) z ≠ 0 := h₁
    rw [← Measure.prod_swap] at hprod
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable hprod)
  -- Section integrals: marginal = ∫ joint
  have hsecx : ∀ᵐ a ∂μ, ∫⁻ b, π.prob (x, y) (a, b) ∂ν = π.prob x a :=
    All_EqIntegral.SinglePSpacePi h₀
  have hsecy : ∀ᵐ b ∂ν, ∫⁻ a, π.prob (x, y) (a, b) ∂μ = π.prob y b :=
    All_EqIntegral.SinglePSpacePi.left h₀
  -- Marginal integrals = 1, so reference measures are nonzero
  have hlawx : π.map x = μ.withDensity (π.prob x) := Map.eq.WithDensityProb
  have hlawy : π.map y = ν.withDensity (π.prob y) := Map.eq.WithDensityProb
  have hix : IsProbabilityMeasure (π.map x) :=
    inferInstance
  have hiy : IsProbabilityMeasure (π.map y) :=
    inferInstance
  have h1x : ∫⁻ a, π.prob x a ∂μ = 1 := by
    have h : (μ.withDensity (π.prob x)) Set.univ = ∫⁻ a, π.prob x a ∂μ := by
      rw [withDensity_apply (π.prob x) MeasurableSet.univ, setLIntegral_univ]
    rw [← hlawx, measure_univ] at h
    simpa using h.symm
  have h1y : ∫⁻ b, π.prob y b ∂ν = 1 := by
    have h : (ν.withDensity (π.prob y)) Set.univ = ∫⁻ b, π.prob y b ∂ν := by
      rw [withDensity_apply (π.prob y) MeasurableSet.univ, setLIntegral_univ]
    rw [← hlawy, measure_univ] at h
    simpa using h.symm
  have hμne : μ ≠ 0 := by
    intro h; rw [h] at h1x; simp [lintegral_zero_measure] at h1x
  have hνne : ν ≠ 0 := by
    intro h; rw [h] at h1y; simp [lintegral_zero_measure] at h1y
  -- Key: for a.e. a (resp. b), section integral is nonzero
  have hkeyx : ∀ᵐ a ∂μ, ∫⁻ b, π.prob (x, y) (a, b) ∂ν ≠ 0 := by
    filter_upwards [hae_x] with a ha
    by_contra hzero
    have hmf : Measurable (fun b ↦ π.prob (x, y) (a, b)) := hpj.comp measurable_prodMk_left
    have hae : ∀ᵐ b ∂ν, π.prob (x, y) (a, b) = 0 :=
      (lintegral_eq_zero_iff hmf).mp hzero
    have hcon : ∀ᵐ b ∂ν, False := by
      filter_upwards [ha, hae] with b hne heq
      exact hne heq
    simpa using hνne (Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hcon))
  have hkeyy : ∀ᵐ b ∂ν, ∫⁻ a, π.prob (x, y) (a, b) ∂μ ≠ 0 := by
    filter_upwards [hae_y] with b hb
    by_contra hzero
    have hmf : Measurable (fun a ↦ π.prob (x, y) (a, b)) := hpj.comp measurable_prodMk_right
    have hae : ∀ᵐ a ∂μ, π.prob (x, y) (a, b) = 0 :=
      (lintegral_eq_zero_iff hmf).mp hzero
    have hcon : ∀ᵐ a ∂μ, False := by
      filter_upwards [hb, hae] with a hne heq
      exact hne heq
    simpa using hμne (Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hcon))
  have hmainx : ∀ᵐ a ∂μ, π.prob x a ≠ 0 := by
    filter_upwards [hsecx, hkeyx] with a hsec hkey
    rw [← hsec]
    simpa using hkey
  refine ⟨hmainx, ?_⟩
  filter_upwards [hsecy, hkeyy] with b hsec hkey
  rw [← hsec]
  simpa using hkey


-- created on 2020-12-08
-- updated on 2026-12-19
