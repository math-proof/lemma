module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec3Morphisms
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite VarietyMorphism
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[continuous_base](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec3Morphisms.lean)
-/
@[path]
private lemma main
  {X Y Z : Scheme.{u}}
  {f : VarietyMorphism X Y} :
-- imply
  Continuous (f : X → Y) :=
-- proof
  f.continuous


/--
[continuous_base](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec3Morphisms.lean)
-/
public abbrev VarietyMorphism.continuous_base := @_root_.main


/--
[pullback_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec3Morphisms.lean)
-/
@[path]
private lemma pullback_id_path
  {X Y Z : Scheme.{u}}
  {U : X.Opens} :
-- imply
  pullbackSections (𝟙 X : VarietyMorphism X X) U = 𝟙 Γ(X, U) :=
-- proof
  Scheme.Hom.id_app U


/--
[pullback_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec3Morphisms.lean)
-/
public abbrev VarietyMorphism.pullback_id := @_root_.pullback_id_path


/--
[pullback_comp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec3Morphisms.lean)
-/
@[path]
private lemma pullback_comp_path
  {X Y Z : Scheme.{u}}
  {f : VarietyMorphism X Y}
  {g : VarietyMorphism Y Z}
  {U : Z.Opens} :
-- imply
  pullbackSections (f ≫ g) U = pullbackSections g U ≫ pullbackSections f (g ⁻¹ᵁ U) :=
-- proof
  Scheme.Hom.comp_app f g U


-- created on 2026-10-23
-- updated on 2026-12-30