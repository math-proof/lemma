module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.AlgebraicGeometryI.code.DimensionDef
open TopologicalSpace Order Topology
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[dimension_eq_krullDim_irreducibleCloseds](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DimensionDef.lean)
-/
@[path]
private lemma main
  {X : Type*}
  [TopologicalSpace X] :
-- imply
  dimension X = krullDim (IrreducibleCloseds X) :=
-- proof
  rfl


/--
[dimension_eq_krullDim_irreducibleCloseds](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DimensionDef.lean)
-/
public abbrev dimension_eq_krullDim_irreducibleCloseds := @_root_.main

/--
[dimension_le_of_isInducing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DimensionDef.lean)
-/
@[path]
private lemma dimension_le_of_isInducing_path
  [TopologicalSpace X]
  [TopologicalSpace Y]
  {f : Y → X}
-- given
  (hf : IsInducing f) :
-- imply
  dimension Y ≤ dimension X :=
-- proof
  IsInducing.topologicalKrullDim_le hf


/--
[dimension_le_of_isInducing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DimensionDef.lean)
-/
public abbrev dimension_le_of_isInducing := @_root_.dimension_le_of_isInducing_path

/--
[dimension_subspace_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DimensionDef.lean)
-/
@[path]
private lemma dimension_subspace_le_path
  {X : Type*}
  [TopologicalSpace X]
  {Y : Set X} :
-- imply
  dimension Y ≤ dimension X :=
-- proof
  topologicalKrullDim_subspace_le X Y


/--
[dimension_subspace_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DimensionDef.lean)
-/
public abbrev dimension_subspace_le := @_root_.dimension_subspace_le_path

/--
[dimension_le_zero_of_discreteTopology](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DimensionDef.lean)
-/
@[path]
private lemma dimension_le_zero_of_discreteTopology_path
  {X : Type*}
  [TopologicalSpace X]
  [DiscreteTopology X] :
-- imply
  dimension X ≤ 0 :=
-- proof
  topologicalKrullDim_zero_of_discreteTopology X


-- created on 2026-10-23
-- updated on 2026-12-30