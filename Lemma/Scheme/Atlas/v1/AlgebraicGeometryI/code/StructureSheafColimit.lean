module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.v1.Atlas.AlgebraicGeometryI.code.StructureSheafColimit
open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite Lec6 Lec6.RegularFunctions
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isFraction_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/StructureSheafColimit.lean)
-/
@[path]
private lemma main
  {R : Type*}
  [CommRing R]
  {U : Opens (PrimeSpectrum.Top R)}
  {f : Π x : U, StructureSheaf.Localizations R x.1} :
-- imply
  StructureSheaf.IsFraction f ↔ ∃ (g : R) (h : R), ∀ x : U, ∃ (hx : h ∉ x.1.asIdeal), f x = LocalizedModule.mk g ⟨h, hx⟩ := by
-- proof
  rfl


/--
[isFraction_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/StructureSheafColimit.lean)
-/
public abbrev Lec6.RegularFunctions.isFraction_iff := @_root_.main



/--
[stalk_eq_colimit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/StructureSheafColimit.lean)
-/
@[path]
private lemma stalk_eq_colimit_path
  {X : TopCat}
  {F : X.Presheaf CommRingCat}
  {x : X} :
-- imply
  F.stalk x = (TopCat.Presheaf.stalkFunctor CommRingCat x).obj F :=
-- proof
  rfl


/--
[stalk_eq_colimit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/StructureSheafColimit.lean)
-/
public abbrev Lec6.RegularFunctions.stalk_eq_colimit := @_root_.stalk_eq_colimit_path



/--
[functionField_eq_stalk_genericPoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/StructureSheafColimit.lean)
-/
@[path]
private lemma functionField_eq_stalk_genericPoint_path
  {X : Scheme}
  [IrreducibleSpace X] :
-- imply
  X.functionField = X.presheaf.stalk (genericPoint X) :=
-- proof
  rfl


/--
[functionField_eq_stalk_genericPoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/StructureSheafColimit.lean)
-/
public abbrev Lec6.RegularFunctions.functionField_eq_stalk_genericPoint := @_root_.functionField_eq_stalk_genericPoint_path



/--
[functionField_germ_injective'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/StructureSheafColimit.lean)
-/
@[path]
private lemma functionField_germ_injective'_path
  {X : Scheme}
  [IsIntegral X]
  {U : X.Opens}
  [Nonempty U] :
-- imply
  Function.Injective (X.germToFunctionField U) :=
-- proof
  Scheme.germToFunctionField_injective X U


-- created on 2026-10-23
-- updated on 2026-12-30