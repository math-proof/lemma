module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.MorphismReconstruction
open AlgebraicGeometry CategoryTheory
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[normal_variety_is_integral_closure_of_function_field](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MorphismReconstruction.lean)
-/
@[path]
private lemma main
  {B A : Type*}
  [CommRing B]
  [IsDomain B]
  [CommRing A]
  [IsDomain A]
  [Algebra B A]
  [Algebra.IsIntegral B A]
  [IsIntegrallyClosed A] :
-- imply
  IsIntegralClosure A B (FractionRing A) := by
-- proof
  have : IsScalarTower B A (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  constructor
  ·
    exact IsFractionRing.injective A (FractionRing A)
  · intro x
    constructor
    ·
      intro hx
      have hxA : IsIntegral A x := hx.tower_top
      exact (isIntegrallyClosed_iff (FractionRing A)).mp inferInstance hxA
    ·
      rintro ⟨y, rfl⟩
      exact (Algebra.IsIntegral.isIntegral (R := B) y).algebraMap


/--
[normal_variety_is_integral_closure_of_function_field](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MorphismReconstruction.lean)
-/
public abbrev normal_variety_is_integral_closure_of_function_field := @_root_.main

/--
[normal_variety_reconstruction_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MorphismReconstruction.lean)
-/
@[path]
private lemma normal_variety_reconstruction_unique_path
  {B A A' K : Type*}
  [CommRing B]
  [IsDomain B]
  [CommRing A]
  [IsDomain A]
  [CommRing A']
  [IsDomain A']
  [CommRing K]
  [Algebra B K]
  [Algebra B A]
  [Algebra.IsIntegral B A]
  [IsIntegrallyClosed A]
  [Algebra A K]
  [IsScalarTower B A K]
  [Algebra B A']
  [Algebra.IsIntegral B A']
  [IsIntegrallyClosed A']
  [Algebra A' K]
  [IsScalarTower B A' K]
  [IsFractionRing A K]
  [IsFractionRing A' K] :
-- imply
  Nonempty (A ≃ₐ[B] A') := by
-- proof
  have hA : IsIntegralClosure A B K := by
    constructor
    · exact IsFractionRing.injective A K
    · intro x
      constructor
      · intro hx
        exact (isIntegrallyClosed_iff K).mp inferInstance hx.tower_top
      · rintro ⟨y, rfl⟩
        exact (Algebra.IsIntegral.isIntegral (R := B) y).algebraMap
  have hA' : IsIntegralClosure A' B K := by
    constructor
    · exact IsFractionRing.injective A' K
    · intro x
      constructor
      · intro hx
        exact (isIntegrallyClosed_iff K).mp inferInstance hx.tower_top
      · rintro ⟨y, rfl⟩
        exact (Algebra.IsIntegral.isIntegral (R := B) y).algebraMap
  exact ⟨IsIntegralClosure.equiv B A K A'⟩


/--
[normal_variety_reconstruction_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MorphismReconstruction.lean)
-/
public abbrev normal_variety_reconstruction_unique := @_root_.normal_variety_reconstruction_unique_path

/--
[corollary22_scheme_iso_over_base](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/MorphismReconstruction.lean)
-/
@[path]
private lemma corollary22_scheme_iso_over_base_path
  {B A A' K : Type}
  [CommRing B]
  [IsDomain B]
  [CommRing A]
  [IsDomain A]
  [CommRing A']
  [IsDomain A']
  [CommRing K]
  [Algebra B K]
  [Algebra B A]
  [Algebra.IsIntegral B A]
  [IsIntegrallyClosed A]
  [Algebra A K]
  [IsScalarTower B A K]
  [Algebra B A']
  [Algebra.IsIntegral B A']
  [IsIntegrallyClosed A']
  [Algebra A' K]
  [IsScalarTower B A' K]
  [IsFractionRing A K]
  [IsFractionRing A' K] :
-- imply
  (corollary22_scheme_iso B A A' K).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap B A)) = Spec.map (CommRingCat.ofHom (algebraMap B A')) := by
-- proof
  unfold corollary22_scheme_iso
  simp only [Functor.mapIso_hom]
  change Spec.map (CommRingCat.ofHom (IsIntegralClosure.equiv B A K A').toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap B A)) =
    Spec.map (CommRingCat.ofHom (algebraMap B A'))
  rw [← Spec.map_comp]
  congr 1
  ext (x : B)
  simp [AlgEquiv.commutes]


-- created on 2026-10-23
-- updated on 2026-12-30