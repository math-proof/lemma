module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.NumberField.PolarDensity
open Filter Topology NumberField IsDedekindDomain NumberField.Set


/--
[eventuallyEq_nhdsNE_of_eventuallyEq_re_gt_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/PolarDensity.lean)
-/
@[path]
private lemma eventuallyEq_nhdsNE_of_eventuallyEq_re_gt_one_aux
  [Field K] [NumberField K]
  {f g : ℂ → ℂ}
-- given
  (hf : MeromorphicAt f (1 : ℂ))
  (hg : MeromorphicAt g (1 : ℂ))
  (hfg : f =ᶠ[nhdsWithin (1 : ℂ) {z : ℂ | (1 : ℝ) < z.re}] g) :
-- imply
  f =ᶠ[𝓝[≠] (1 : ℂ)] g := by
-- proof
  apply (hf.frequently_eq_iff_eventuallyEq hg).mp
  have hcl : (1 : ℂ) ∈ closure {z : ℂ | (1 : ℝ) < z.re} := by
    rw [Complex.closure_setOfPred_lt_re]
    simp
  let : NeBot (nhdsWithin (1 : ℂ) {z : ℂ | (1 : ℝ) < z.re}) :=
    mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact hfg.frequently.filter_mono <| nhdsWithin_mono (1 : ℂ) <| by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    simp at hz

/--
[HasPolarDensity.unique](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/PolarDensity.lean)
-/
@[path]
private lemma main
  [Field K] [NumberField K]
  {S : Set (HeightOneSpectrum (𝓞 K))}
  {ρ₁ ρ₂ : ℚ}
-- given
  (h₀ : S.HasPolarDensity ρ₁)
  (h₁ : S.HasPolarDensity ρ₂) :
-- imply
  ρ₁ = ρ₂ := by
-- proof
  obtain ⟨n₁, m₁, F₁, hmer₁, hcont₁, hord₁, rfl⟩ := h₀
  obtain ⟨n₂, m₂, F₂, hmer₂, hcont₂, hord₂, rfl⟩ := h₁
  have hpow : F₁ ^ (n₂ : ℕ) =ᶠ[nhdsWithin (1 : ℂ) {z : ℂ | (1 : ℝ) < z.re}]
    F₂ ^ (n₁ : ℕ) := by
    filter_upwards [hcont₁, hcont₂] with z hz₁ hz₂
    simp only [Pi.pow_apply]
    rw [hz₁, hz₂, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hne := eventuallyEq_nhdsNE_of_eventuallyEq_re_gt_one_aux (K := K)
    (hmer₁.pow _) (hmer₂.pow _) hpow
  have hord := meromorphicOrderAt_congr hne
  rw [meromorphicOrderAt_pow hmer₁, meromorphicOrderAt_pow hmer₂,
    hord₁, hord₂] at hord
  have horderZ : ((n₂ : ℕ) : ℤ) * -m₁ = ((n₁ : ℕ) : ℤ) * -m₂ := by
    exact_mod_cast hord
  have hint : m₁ * ((n₂ : ℕ) : ℤ) = m₂ * ((n₁ : ℕ) : ℤ) := by
    simpa [mul_comm] using congrArg Neg.neg horderZ
  rw [div_eq_div_iff (by exact_mod_cast n₁.ne_zero) (by exact_mod_cast n₂.ne_zero)]
  exact_mod_cast hint

/--
[hasPolarDensity_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/PolarDensity.lean)
-/
@[path]
private lemma hasPolarDensity_empty_aux
  [Field K] [NumberField K] :
-- imply
  (∅ : Set (HeightOneSpectrum (𝓞 K))).HasPolarDensity 0 := by
-- proof
  refine ⟨1, 0, fun _ => 1, MeromorphicAt.const (1 : ℂ) (1 : ℂ), ?_, ?_, ?_⟩
  ·
    filter_upwards with z
    simp [NumberField.partialDedekindZeta_empty]
  · simpa using meromorphicOrderAt_const (𝕜 := ℂ) (1 : ℂ) (1 : ℂ)
  · simp


-- created on 2026-10-20
-- updated on 2026-12-06
