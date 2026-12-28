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
public import Class.v1.Atlas.GeometryOfManifolds.code.PontrjaginObstructions
public import Structure.HasChernPontrjaginData.Int.Int.Eq_EulerHtop

@[expose] public section

set_option autoImplicit false
open scoped Manifold


/-- First Pontrjagin number $p_1 \cdot [M] = c_1^2 - 2 c_2$, the Whitney sum relation for an
almost complex $4$-manifold. -/
def HasChernPontrjaginData.p₁ {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ⊤ M] [CompactSpace M]
    [Mfd4Topology M]
    (hcp : HasChernPontrjaginData M) : ℤ :=
  hcp.c₁_sq - 2 * hcp.c₂


