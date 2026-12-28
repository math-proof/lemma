/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section34.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section26.Part8
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section26
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section31
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section33
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section31.Part7
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section33.Part2
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Order.Directed
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Topology.Sets.Opens
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section34.Part7
public import Structure.CapProduct.CapProductPairing.Type.AddCommGroupCohomGrp.Module_CohomGrp.Type.AddCommGroupRelHomGrpN.Module_RelHomGrpN.Type.AddCommGroupRelHomGrpQ.Module_RelHomGrpQ.FunctionCohomGrpFunctionRelHomGrpNRelHomGrpQ
@[expose] public section
open CategoryTheory AlgebraicTopology TopologicalSpace SingularCohomology


namespace CapProduct

variable (R : Type) [CommRing R]
/-- **Geometrically situated cap-product pairing.**  A
`CapProductPairing` tagged with the data of an open set `Y` and a subset
`K ⊆ Y` in some ambient space `X`; this provides the geometric context
(open set, compact subset, etc.) needed for the excision-and-projection
argument used in Lemma 34.3. -/
structure CapProductPairingOf (R : Type) [CommRing R]
    {X : Type*} [TopologicalSpace X] (Y K : Set X) (hY : IsOpen Y) (hK : K ⊆ Y)
    extends CapProductPairing R

end CapProduct
