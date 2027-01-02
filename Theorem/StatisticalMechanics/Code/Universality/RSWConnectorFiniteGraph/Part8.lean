module
import all Def.StatisticalMechanics.Code.Universality.RSWLowestCrossing.Part76
import all Def.StatisticalMechanics.Code.Universality.RSWLowestCrossing.Part77
public import Theorem.StatisticalMechanics.Code.Universality.RSWGapSymmetry.Part4
public import Theorem.StatisticalMechanics.Code.Universality.RSWExtremalTraceContact
public import Theorem.StatisticalMechanics.Code.Universality.RSWExtremalSelectionObstruction
public import Theorem.StatisticalMechanics.Code.BeffaraDC.PlanarFKDuality.Part6
public import Theorem.StatisticalMechanics.Code.FK.MonoBC.Part4
public import Theorem.StatisticalMechanics.Code.FK.OffCentreDomination.Part13
public import Theorem.StatisticalMechanics.Code.FK.WeightedParameterMonotoneClosed
public import Theorem.StatisticalMechanics.Code.FrontierD.FKBoundarySingleMerge
public import Theorem.StatisticalMechanics.Code.Lattice.PeierlsHoleFreeBoundary.Part4
public import Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part11
open Finset SimpleGraph Set


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/RSWConnectorFiniteGraph.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open StatMech.Percolation StatMech.Lattice StatMech.RSW.Box

noncomputable section

theorem rlc_connectorEdge_exists_lift {n : Int}
    (gamma : RlcRightDiagonalPath n) (gamma' : RlcLeftDiagonalPath n)
    {e : Sym2 (Site 2)} (he : e ∈ rlc_connectorEdges gamma gamma') :
    ∃ f : Sym2 (RlcConnectorVertex n), f.map Subtype.val = e := by
  rw [rlc_connectorEdges, Finset.mem_filter, mem_edgesWithinFinset] at he
  obtain ⟨x, hx, y, hy, rfl⟩ := he.1
  let xf : RlcConnectorVertex n := ⟨x, by
    simpa [RlcConnectorVertex, rlc_connectorBox] using hx⟩
  let yf : RlcConnectorVertex n := ⟨y, by
    simpa [RlcConnectorVertex, rlc_connectorBox] using hy⟩
  exact ⟨s(xf, yf), by simp [Sym2.map_mk, xf, yf]⟩

end
end StatMech.Universality
