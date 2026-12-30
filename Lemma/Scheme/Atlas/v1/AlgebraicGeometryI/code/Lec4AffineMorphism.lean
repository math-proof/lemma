module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.AlgebraicGeometryI.code.Lec4AffineMorphism
open AlgebraicGeometry CategoryTheory
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isAffineMorphism_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec4AffineMorphism.lean)
-/
@[path]
private lemma main
  {X Y : Scheme.{u}}
  {f : X ⟶ Y} :
-- imply
  IsAffineMorphism f ↔ ∀ (U : Y.Opens), IsAffineOpen U → IsAffineOpen (f ⁻¹ᵁ U) :=
-- proof
  isAffineHom_iff f


/--
[isAffineMorphism_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec4AffineMorphism.lean)
-/
public abbrev isAffineMorphism_iff := @_root_.main

/--
[isAffineMorphism_of_affine_open_cover](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec4AffineMorphism.lean)
-/
@[path]
private lemma isAffineMorphism_of_affine_open_cover_path
  {X Y : Scheme.{u}}
  {f : X ⟶ Y}
-- given
  (H : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ IsAffineOpen U ∧ IsAffineOpen (f ⁻¹ᵁ U)) :
-- imply
  IsAffineMorphism f :=
-- proof
  isAffineHom_of_forall_exists_isAffineOpen f H


-- created on 2026-10-23
-- updated on 2026-12-30