import Mathlib
import Initialize.Tactic.Attr.Basic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/--
[AlgebraicGeometry_isIso_of_isIso_of_isPullback_of_flat_of_surjective](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgebraicGeometry_isIso_of_isIso_of_isPullback_of_flat_of_surjective.lean)
-/
@[path]
private lemma main
  {S S' A B A' B' : Scheme.{0}}
  {b : S' ⟶ S} [Flat b] [Surjective b] [QuasiCompact b]
  {h₀ : A ⟶ S}
  {h₁ : B ⟶ S}
  {φ : A ⟶ B}
  {h₂ : A' ⟶ S'}
  {h₃ : B' ⟶ S'}
  {φ' : A' ⟶ B'}
  {h₄ : A' ⟶ A}
  {h₅ : B' ⟶ B}
  {h₆ : IsPullback h₄ h₂ h₀ b}
  {h₇ : IsPullback h₅ h₃ h₁ b}
-- given
  (h₈ : φ ≫ h₁ = h₀)
  (h₉ : φ' ≫ h₃ = h₂)
  (u : φ' ≫ h₅ = h₄ ≫ φ)
  (v : IsIso φ') :
-- imply
  IsIso φ := by
-- proof
  have outer : IsPullback (φ' ≫ h₃) h₄ b (φ ≫ h₁) := by
    rw [h₉, h₈]
    exact h₆.flip
  have sq : IsPullback φ' h₄ h₅ φ := IsPullback.of_right outer u h₇.flip

  have hS : Surjective h₅ := MorphismProperty.of_isPullback h₇.flip inferInstance
  have hF : Flat h₅ := MorphismProperty.of_isPullback h₇.flip inferInstance
  have hQ : QuasiCompact h₅ := MorphismProperty.of_isPullback h₇.flip inferInstance
  have hQ' : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) h₅ := ⟨⟨hS, hF⟩, hQ⟩
  have hP : (MorphismProperty.isomorphisms Scheme.{0}) φ' := (MorphismProperty.isomorphisms.iff _).mpr v
  exact (MorphismProperty.isomorphisms.iff _).mp
    (MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme.{0})
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq hQ' hP)


-- created on 2026-10-05
-- updated on 2027-01-01
