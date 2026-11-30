module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.CartierDivisorGroup.Part2
open CartierDivisorGroup
open scoped nonZeroDivisors
open FractionalIdeal
public section


/--
[isPrincipal_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CartierDivisorGroup.lean)
-/
@[path]
private lemma main
  [CommRing A] [IsDedekindDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  {D : CartierDivisorGroup A K} :
-- imply
  D ∈ (principalDivisor A K).range ↔ ∃ x : K, FractionalIdeal.spanSingleton A⁰ x = D.toFractionalIdeal A K := by
-- proof
  unfold principalDivisor toFractionalIdeal CartierDivisorGroup.toUnits
  exact mem_principal_ideals_iff


lemma CartierDivisorGroup.isPrincipal_iff
  [CommRing A] [IsDedekindDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  {D : CartierDivisorGroup A K} :
-- imply
  D ∈ (principalDivisor A K).range ↔ ∃ x : K, FractionalIdeal.spanSingleton A⁰ x = D.toFractionalIdeal A K :=
-- proof
  main


/--
[linearlyEquivalent_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CartierDivisorGroup.lean)
-/
@[path]
private lemma linearlyEquivalent_iff_aux
  [CommRing A] [IsDedekindDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  {D₁ D₂ : CartierDivisorGroup A K} :
-- imply
  (QuotientGroup.mk' (principalDivisor A K).range D₁ = QuotientGroup.mk' (principalDivisor A K).range D₂) ↔ ∃ x : Kˣ, D₁ * principalDivisor A K x = D₂ := by
-- proof
  rw [QuotientGroup.mk'_eq_mk']
  simp only [MonoidHom.mem_range]
  constructor
  ·
    rintro ⟨z, ⟨x, rfl⟩, h⟩
    exact ⟨x, h⟩
  ·
    rintro ⟨x, h⟩
    exact ⟨principalDivisor A K x, ⟨x, rfl⟩, h⟩


lemma CartierDivisorGroup.linearlyEquivalent_iff
  [CommRing A] [IsDedekindDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  {D₁ D₂ : CartierDivisorGroup A K} :
-- imply
  (QuotientGroup.mk' (principalDivisor A K).range D₁ = QuotientGroup.mk' (principalDivisor A K).range D₂) ↔ ∃ x : Kˣ, D₁ * principalDivisor A K x = D₂ :=
-- proof
  linearlyEquivalent_iff_aux


-- created on 2026-10-23
