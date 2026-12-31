import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.AlgebraicGeometryI.code.SeparatednessDefinition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SeparatednessDefinition


open SeparatednessDefinition

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/--
[isSeparatedVariety_iff_diagonal_isClosedImmersion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SeparatednessDefinition.lean)
-/
@[path]
private lemma isSeparatedVariety_iff_diagonal_isClosedImmersion
  {k : Type u}
  [Field k]
  {X : Scheme.{u}}
  {f : X ⟶ SpecK k} :
-- imply
  IsSeparatedVariety k f ↔ IsClosedImmersion (diagonalMorphism k f) :=
-- proof
  isSeparated_iff f


/--
[affine_isSeparated](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SeparatednessDefinition.lean)
-/
@[path]
private lemma affine_isSeparated
  {k : Type u}
  [Field k]
  {X : Scheme.{u}}
  [IsAffine X]
  {f : X ⟶ SpecK k} :
-- imply
  IsSeparatedVariety k f :=
-- proof
  inferInstance


/--
[affine_diagonal_isClosedImmersion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SeparatednessDefinition.lean)
-/
@[path]
private lemma affine_diagonal_isClosedImmersion
  {k : Type u}
  [Field k]
  {X : Scheme.{u}}
  [IsAffine X]
  {f : X ⟶ SpecK k} :
-- imply
  IsClosedImmersion (diagonalMorphism k f) :=
-- proof
  (isSeparatedVariety_iff_diagonal_isClosedImmersion).mp (affine_isSeparated)


-- created on 2026-10-23
