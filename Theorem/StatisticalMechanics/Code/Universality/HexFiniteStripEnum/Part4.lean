module
import all Def.StatisticalMechanics.Code.Universality.HexFiniteStripEnum.Part3
public import Theorem.StatisticalMechanics.Code.Universality.HexConcreteRegion.Part5
public import Theorem.StatisticalMechanics.Code.Universality.HexBoundaryAssign.Part3
public import Def.StatisticalMechanics.Code.Universality.HexFiniteStripEnum.Part3


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/HexFiniteStripEnum.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open Complex

open HexWalk

open scoped BigOperators


@[simp] theorem hexStrip_finiteRegion_of_superset_verts (M verts : Finset ℂ) (a : ℂ)
    (ha : a ∈ M) (hsub : hexStrip_verts M ⊆ verts) :
    (hexStrip_finiteRegion_of_superset M verts a ha hsub).verts = verts := by rfl

@[simp] theorem hexStrip_finiteRegion_of_superset_mids (M verts : Finset ℂ) (a : ℂ)
    (ha : a ∈ M) (hsub : hexStrip_verts M ⊆ verts) :
    (hexStrip_finiteRegion_of_superset M verts a ha hsub).mids = M := by rfl


end StatMech.Universality
