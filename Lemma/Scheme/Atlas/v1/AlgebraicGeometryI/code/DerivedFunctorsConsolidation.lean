module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.AlgebraicGeometryI.code.DerivedFunctorsConsolidation
open CategoryTheory CategoryTheory.Limits DerivedFunctorsDefs CohomologyConnection
open DerivedFunctorsDefs CohomologyConnection
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[rightDerived_injective_is_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DerivedFunctorsConsolidation.lean)
-/
@[path]
private lemma main
  {C : Type u}
  [Category.{v} C]
  [Abelian C]
  [EnoughInjectives C]
  {F : C ⥤ D}
  [F.Additive]
  {n : ℕ}
  {X : C}
  [Injective X]
-- given
  (hn : 0 < n) :
-- imply
  IsZero ((F.rightDerived n).obj X) := by
-- proof
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact F.isZero_rightDerived_obj_injective_succ k X
section PartC
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {D : Type*} [Category D] [Abelian D]


/--
[rightDerived_injective_is_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DerivedFunctorsConsolidation.lean)
-/
public abbrev rightDerived_injective_is_zero := @_root_.main

/--
[effaceable_implies_universal_uniqueness](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DerivedFunctorsConsolidation.lean)
-/
@[path]
private lemma effaceable_implies_universal_uniqueness_path
  {C : Type u}
  [Category.{v} C]
  [Abelian C]
  {T : CohomDeltaFunctor C D}
-- given
  (hT : T.IsEffaceable) :
-- imply
  ∀ (G : CohomDeltaFunctor C D) (m₁ m₂ : T.Morphism G), m₁.η 0 = m₂.η 0 → ∀ n, m₁.η n = m₂.η n :=
-- proof
  fun G m₁ m₂ h₀ => effaceable_morphism_unique T G hT m₁ m₂ h₀


/--
[effaceable_implies_universal_uniqueness](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DerivedFunctorsConsolidation.lean)
-/
public abbrev effaceable_implies_universal_uniqueness := @_root_.effaceable_implies_universal_uniqueness_path

/--
[effaceable_implies_universal_existence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DerivedFunctorsConsolidation.lean)
-/
@[path]
private lemma effaceable_implies_universal_existence_path
  {C : Type u}
  [Category.{v} C]
  [Abelian C]
  {T : CohomDeltaFunctor C D}
-- given
  (hT : T.IsEffaceable) :
-- imply
  ∀ (G : CohomDeltaFunctor C D) (η₀ : T.T 0 ⟶ G.T 0), ∃ (m : T.Morphism G), m.η 0 = η₀ :=
-- proof
  fun G η₀ =>
    effaceable_morphism_exists T G hT.toIsEffaceableMorphism η₀


/--
[effaceable_implies_universal_existence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DerivedFunctorsConsolidation.lean)
-/
public abbrev effaceable_implies_universal_existence := @_root_.effaceable_implies_universal_existence_path

/--
[effaceable_implies_universal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DerivedFunctorsConsolidation.lean)
-/
@[path]
private lemma effaceable_implies_universal_path
  {C : Type u}
  [Category.{v} C]
  [Abelian C]
  {T : CohomDeltaFunctor C D}
-- given
  (hT : T.IsEffaceable) :
-- imply
  T.IsUniversal where extend :=
-- proof
  effaceable_implies_universal_existence_path T hT
    unique := effaceable_implies_universal_uniqueness_path T hT
section PartE
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {D : Type*} [Category D] [Abelian D]
end PartE


-- created on 2026-10-23
-- updated on 2026-12-30