/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/PontrjaginObstructions.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic
public import Def.v1.Atlas.GeometryOfManifolds.code.PontrjaginObstructions.Part4
@[expose] public section
open scoped Manifold


/-- Witness that an almost complex structure `J` has first Chern class with prescribed coordinates
in the basis of $H^2(M; \mathbb{Z})$. -/
structure HasFirstChernClassGeneral
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ⊤ M] [CompactSpace M]
    (J : Mfd4AlmostComplexStr M)
    (obsData : AlmostComplexObstructionDataGeneral M) where
  c₁_coords : Fin obsData.rank_H2 → ℤ
