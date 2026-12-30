module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.PullbackPresheafDef
open CategoryTheory TopologicalSpace Opposite TopCat TopCat.Presheaf
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[pullbackPresheaf_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PullbackPresheafDef.lean)
-/
@[path]
private lemma main
  {C : Type u}
  [Category.{v} C]
  [Limits.HasColimits C]
  {X Y : TopCat.{v}}
  {f : X ⟶ Y}
  {𝒢 : Y.Presheaf C} :
-- imply
  pullbackPresheaf C f 𝒢 = (pullback C f).obj 𝒢 :=
-- proof
  rfl


-- created on 2026-10-23
-- updated on 2026-12-30