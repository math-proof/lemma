module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec8CompleteVarieties
open AlgebraicGeometry CategoryTheory Limits Formalization Formalization.Lec8CompleteVarieties
public section


/--
[lemma19_ii_image_complete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec8CompleteVarieties.lean)
-/
@[path]
private lemma main
  {X Z S : Scheme.{u}}
  {f : X ⟶ Z}
  {hX : X ⟶ S} [IsProper hX]
  {hZ : Z ⟶ S} [IsSeparated hZ]
-- given
  (hcomm : f ≫ hZ = hX) :
-- imply
  IsClosedImmersion f.imageι ∧ IsProper f.toImage := by
-- proof
  have hfhZ_proper : IsProper (f ≫ hZ) := hcomm ▸ ‹IsProper hX›
  have hf_proper : IsProper f := @IsProper.of_comp _ _ _ f hZ hfhZ_proper _
  refine ⟨inferInstance, @IsProper.of_comp _ _ _ f.toImage f.imageι ?_ inferInstance⟩
  rwa [f.toImage_imageι]


lemma Formalization.Lec8CompleteVarieties.lemma19_ii_image_complete
  {X Z S : Scheme.{u}}
  {f : X ⟶ Z}
  {hX : X ⟶ S} [IsProper hX]
  {hZ : Z ⟶ S} [IsSeparated hZ]
-- given
  (hcomm : f ≫ hZ = hX) :
-- imply
  IsClosedImmersion f.imageι ∧ IsProper f.toImage :=
-- proof
  main hcomm


-- created on 2026-10-23
