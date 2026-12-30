module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec4Dimension
open TopologicalSpace
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[noetherianTopologicalDim_eq_krullDim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec4Dimension.lean)
-/
@[path]
private lemma main
  {X : Type*}
  [TopologicalSpace X]
  [TopologicalSpace.NoetherianSpace X] :
-- imply
  noetherianTopologicalDim X = Order.krullDim (IrreducibleCloseds X) :=
-- proof
  rfl


/--
[noetherianTopologicalDim_eq_krullDim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec4Dimension.lean)
-/
public abbrev noetherianTopologicalDim_eq_krullDim := @_root_.main

/--
[noetherianTopologicalDim_eq_topologicalKrullDim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec4Dimension.lean)
-/
@[path]
private lemma noetherianTopologicalDim_eq_topologicalKrullDim_path
  {X : Type*}
  [TopologicalSpace X]
  [TopologicalSpace.NoetherianSpace X] :
-- imply
  noetherianTopologicalDim X = topologicalKrullDim X :=
-- proof
  rfl


-- created on 2026-10-23
-- updated on 2026-12-30