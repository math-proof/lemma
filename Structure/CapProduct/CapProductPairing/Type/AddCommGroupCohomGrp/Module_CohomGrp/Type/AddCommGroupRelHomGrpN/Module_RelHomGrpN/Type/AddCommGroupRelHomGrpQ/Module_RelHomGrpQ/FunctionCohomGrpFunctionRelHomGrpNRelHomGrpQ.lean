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
@[expose] public section
open CategoryTheory AlgebraicTopology TopologicalSpace SingularCohomology


namespace CapProduct

variable (R : Type) [CommRing R]
/-- **Abstract cap-product pairing** (Section 34).  A bundled
specification of a cap-product: three `R`-modules (`CohomGrp`, the
"cohomology group" acting; and two "relative homology groups" `RelHomGrpN`
and `RelHomGrpQ`) together with a bilinear pairing
`cap : CohomGrp →ₗ[R] RelHomGrpN →ₗ[R] RelHomGrpQ`.  This abstracts the
algebraic structure of the cap product `H^p(Y; R) ⊗ H_{p+q}(Y, A) → H_q(Y, A)`
so that the projection-and-excision proof of Lemma 34.3 works at the level
of an axiomatic interface, free of singular-cohomology specifics. -/
structure CapProductPairing (R : Type) [CommRing R] where
  CohomGrp : Type
  [instCohomACG : AddCommGroup CohomGrp]
  [instCohomMod : Module R CohomGrp]
  RelHomGrpN : Type
  [instRelHomNACG : AddCommGroup RelHomGrpN]
  [instRelHomNMod : Module R RelHomGrpN]
  RelHomGrpQ : Type
  [instRelHomQACG : AddCommGroup RelHomGrpQ]
  [instRelHomQMod : Module R RelHomGrpQ]
  cap : CohomGrp →ₗ[R] RelHomGrpN →ₗ[R] RelHomGrpQ

end CapProduct
