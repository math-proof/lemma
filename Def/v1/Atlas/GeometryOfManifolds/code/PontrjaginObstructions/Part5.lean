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
public import Structure.HasFirstChernClassGeneral.FunctionFinRankH2ObsDataInt
public import Structure.AlmostComplexObstructionData.Nat.EqRank_H2B₂QHtop.FunctionFunctionS_Int.All_EqPairingS

@[expose] public section

set_option autoImplicit false
open scoped Manifold


/-- Forget the link to `Mfd4Topology` and produce general almost-complex obstruction data. -/
def AlmostComplexObstructionData.toGeneral
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ⊤ M] [CompactSpace M]
    [htop : Mfd4Topology M]
    (obsData : AlmostComplexObstructionData M) :
    AlmostComplexObstructionDataGeneral M where
  rank_H2 := obsData.rank_H2
  euler := htop.euler
  signature := htop.Q.signature
  pairing := obsData.pairing
  pairing_symm := obsData.pairing_symm

