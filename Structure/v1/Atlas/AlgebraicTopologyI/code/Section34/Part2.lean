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
public import Structure.CapProduct.CapProductPairingOf.CapProductPairing
open CategoryTheory AlgebraicTopology TopologicalSpace SingularCohomology


public noncomputable section

namespace CapProduct

variable (R : Type) [CommRing R]

attribute [instance] CapProductPairing.instCohomACG CapProductPairing.instCohomMod
  CapProductPairing.instRelHomNACG CapProductPairing.instRelHomNMod
  CapProductPairing.instRelHomQACG CapProductPairing.instRelHomQMod

/-- **Abstract excision data.**  When `V ⊆ U` are two open subsets both
containing `K`, the inclusion-induced relative-homology maps
`H_*(V, V \ K) → H_*(U, U \ K)` are isomorphisms (excision); the
`ExcisionData` bundles the *inverse* linear maps as opaque morphisms,
without yet requiring them to be specific singular-homology
isomorphisms.  This is what lets the abstract Lemma 34.3 talk about
excision without proving it. -/
structure ExcisionData (R : Type) [CommRing R]
    {X : Type*} [TopologicalSpace X] {K U V : Set X}
    (hK : IsClosed K) (hVU : V ⊆ U)
    (pairU : CapProductPairing R) (pairV : CapProductPairing R) where
  excInvN : pairU.RelHomGrpN →ₗ[R] pairV.RelHomGrpN
  excInvQ : pairU.RelHomGrpQ →ₗ[R] pairV.RelHomGrpQ

/-- **Abstract projection formula.**  For two cap-product pairings
`pairY, pairZ` representing the cap products on a "smaller" space `Y` and
a "larger" space `Z`, this structure bundles a pullback on cohomology
together with pushforwards on the two relative-homology groups, such that
the diagram `f_*(f^*b ⌢ x) = b ⌢ f_*x` commutes.  This is the algebraic
content of the projection (naturality) formula for the cap product. -/
structure ProjectionFormula (R : Type) [CommRing R]
    (pairY pairZ : CapProductPairing R) where
  pullback : pairZ.CohomGrp →ₗ[R] pairY.CohomGrp
  pushforwardN : pairY.RelHomGrpN →ₗ[R] pairZ.RelHomGrpN
  pushforwardQ : pairY.RelHomGrpQ →ₗ[R] pairZ.RelHomGrpQ
  formula : ∀ (b : pairZ.CohomGrp) (x : pairY.RelHomGrpN),
    pushforwardQ (pairY.cap (pullback b) x) = pairZ.cap b (pushforwardN x)

end CapProduct
end
