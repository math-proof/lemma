module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.v1.Atlas.AlgebraicGeometryI.code.GraphMorphismDef
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[graphMorphism_snd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GraphMorphismDef.lean)
-/
@[path]
private lemma main
  {S X Y : Scheme.{u}}
  {f : X ⟶ Y}
  {sX : X ⟶ S}
  {sY : Y ⟶ S}
-- given
  (w : sX = f ≫ sY) :
-- imply
  graphMorphism f sX sY w ≫ pullback.snd sX sY = f :=
-- proof
  pullback.lift_snd _ _ _


/--
[graphMorphism_snd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GraphMorphismDef.lean)
-/
public abbrev AlgebraicGeometry.graphMorphism_snd := @_root_.main



/--
[graphMorphism_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GraphMorphismDef.lean)
-/
@[path]
private lemma graphMorphism_id_path
  {S X Y : Scheme.{u}}
  {f : X ⟶ Y}
  {sX : X ⟶ S}
  {sY : Y ⟶ S}
  {sX : X ⟶ S}
-- given
  (w : sX = f ≫ sY) :
-- imply
  graphMorphism (𝟙 X) sX sX (Category.id_comp sX) = pullback.diagonal sX := by
-- proof
  unfold graphMorphism pullback.diagonal
  congr 1


/--
[graphMorphism_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GraphMorphismDef.lean)
-/
public abbrev AlgebraicGeometry.graphMorphism_id := @_root_.graphMorphism_id_path


/--
[graphMorphism_fst](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GraphMorphismDef.lean)
-/
@[path]
private lemma graphMorphism_fst_eq_path
  {S X Y : Scheme.{u}}
  {f : X ⟶ Y}
  {sX : X ⟶ S}
  {sY : Y ⟶ S}
-- given
  (w : sX = f ≫ sY) :
-- imply
  graphMorphism f sX sY w ≫ pullback.fst sX sY = 𝟙 X := by
-- proof
  apply AlgebraicGeometry.graphMorphism_fst f sX sY w


-- created on 2026-10-23
-- updated on 2026-12-30