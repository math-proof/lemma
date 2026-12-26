module
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.AlgebraicGeometryI.code.Lec10SheafModules
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open AlgebraicGeometry


/--
[sheafOfOXModules_eq_sheafOfModules](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec10SheafModules.lean)
-/
@[path]
private lemma main
  {X : Scheme.{u}} :
-- imply
  SheafOfOXModules X = SheafOfModules.{u} X.ringCatSheaf :=
-- proof
  rfl

/--
[sheafOfOXModules_eq_sheafOfModules](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec10SheafModules.lean)
-/
public abbrev sheafOfOXModules_eq_sheafOfModules := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
