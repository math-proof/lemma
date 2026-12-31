import Initialize.Tactic.Attr.Basic


/--
[AlgHom_length_cotangent_le_and_congruenceIdeal_le_of_surjective](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgHom_length_cotangent_le_and_congruenceIdeal_le_of_surjective.lean)
-/
@[path]
private lemma main
  [CommRing 𝒪] [CommRing R] [Algebra 𝒪 R] [CommRing T] [Algebra 𝒪 T]
  {φ : R →ₐ[𝒪] T}
  {h₀ : R →ₐ[𝒪] 𝒪}
  {h₁ : T →ₐ[𝒪] 𝒪}
-- given
  (h₂ : Function.Surjective φ)
  (h₃ : h₁.comp φ = h₀) :
-- imply
  Module.length 𝒪 (RingHom.ker h₁).Cotangent ≤ Module.length 𝒪 (RingHom.ker h₀).Cotangent ∧
      (RingHom.ker h₀).annihilator.map h₀ ≤ (RingHom.ker h₁).annihilator.map h₁ := by
-- proof
  have hmem : ∀ r, r ∈ RingHom.ker h₀ ↔ φ r ∈ RingHom.ker h₁ := fun r => by
    rw [RingHom.mem_ker, RingHom.mem_ker, ← AlgHom.congr_fun h₃ r]; rfl
  have hcomap : RingHom.ker h₀ ≤ (RingHom.ker h₁).comap φ := fun r hr =>
    Ideal.mem_comap.mpr ((hmem r).mp hr)
  constructor
  · refine Module.length_le_of_surjective (Ideal.mapCotangent _ _ φ hcomap) ?_
    intro m
    obtain ⟨⟨t, ht⟩, rfl⟩ := (RingHom.ker h₁).toCotangent_surjective m
    obtain ⟨r, rfl⟩ := h₂ t
    exact ⟨(RingHom.ker h₀).toCotangent ⟨r, (hmem r).mpr ht⟩, by simp⟩
  · refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    rw [Ideal.mem_comap, show h₀ x = h₁ (φ x) from (AlgHom.congr_fun h₃ x).symm]
    refine Ideal.mem_map_of_mem _ ?_
    rw [Submodule.mem_annihilator] at hx ⊢
    intro t ht
    obtain ⟨r, rfl⟩ := h₂ t
    rw [smul_eq_mul, ← map_mul, ← smul_eq_mul, hx r ((hmem r).mpr ht), map_zero]


-- created on 2026-10-05
-- updated on 2026-12-31
