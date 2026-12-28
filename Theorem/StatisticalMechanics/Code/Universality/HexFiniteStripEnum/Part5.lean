module
import all Def.StatisticalMechanics.Code.Universality.HexFiniteStripEnum.Part2
import all Def.StatisticalMechanics.Code.Universality.HexFiniteStripEnum.Part4
public import Theorem.StatisticalMechanics.Code.Universality.HexConcreteRegion.Part5
public import Theorem.StatisticalMechanics.Code.Universality.HexBoundaryAssign.Part3
public import Def.StatisticalMechanics.Code.Universality.HexFiniteStripEnum.Part4
public section


/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/HexFiniteStripEnum.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

@[simp]
theorem hexStrip_region_finiteRegion_mids (R : HexRegion) (M : Finset ℂ)
  (h : R.start ∈ M) : (hexStrip_region_finiteRegion R M h).mids = M := by rfl

@[simp]
theorem hexStrip_region_finiteRegion_start (R : HexRegion) (M : Finset ℂ)
  (h : R.start ∈ M) : (hexStrip_region_finiteRegion R M h).start = R.start := by rfl

@[simp]
theorem hexStrip_region_finiteRegion_verts (R : HexRegion) (M : Finset ℂ)
  (h : R.start ∈ M) : (hexStrip_region_finiteRegion R M h).verts = hexStrip_verts M := by rfl


theorem hexStrip_single_closure (a : ℂ) (w : HexWalk)
  (h : ∀ m ∈ w.mids, m ∈ ({a} : Finset ℂ)) :
  ∀ x ∈ w.vertices, x ∈ hexStrip_verts ({a} : Finset ℂ) :=
  hexStrip_vertexBound ({a} : Finset ℂ) w h


end StatMech.Universality
