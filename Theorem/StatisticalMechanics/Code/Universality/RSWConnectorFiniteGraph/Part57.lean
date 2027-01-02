module
import all Def.StatisticalMechanics.Code.FK.OffCentreDomination.Part2
import all Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part52
import all Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part78
public import Theorem.StatisticalMechanics.Code.Universality.RSWGapSymmetry.Part4
public import Theorem.StatisticalMechanics.Code.Universality.RSWExtremalTraceContact
public import Theorem.StatisticalMechanics.Code.Universality.RSWExtremalSelectionObstruction
public import Theorem.StatisticalMechanics.Code.BeffaraDC.PlanarFKDuality.Part6
public import Theorem.StatisticalMechanics.Code.FK.MonoBC.Part4
public import Theorem.StatisticalMechanics.Code.FK.OffCentreDomination.Part13
public import Theorem.StatisticalMechanics.Code.FK.WeightedParameterMonotoneClosed
public import Theorem.StatisticalMechanics.Code.FrontierD.FKBoundarySingleMerge
public import Theorem.StatisticalMechanics.Code.Lattice.PeierlsHoleFreeBoundary.Part4
public import Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part78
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

theorem rlc_connectorInnerCollaredOuterVertex_injective {n : Int}
    (gamma : RlcRightDiagonalPath n) (gamma' : RlcLeftDiagonalPath n) :
    Function.Injective
      (rlc_connectorInnerCollaredOuterVertex gamma gamma') := by
  intro x y hxy
  apply Subtype.ext
  exact rlc_connectorCollaredOuterTargetVertex_injective
    gamma gamma' hxy

theorem rlc_connectorInnerCollaredOuter_adjMatch {n : Int}
    (gamma : RlcRightDiagonalPath n) (gamma' : RlcLeftDiagonalPath n) :
    FK.ocd_AdjMatch (rlc_connectorInnerGraph gamma gamma')
      (rlc_connectorCollaredOuterDualGraph gamma gamma')
      (rlc_connectorInnerCollaredOuterVertex gamma gamma') := by
  intro x y
  exact rlc_connectorCollaredOuterDualGraph_adjMatch
    gamma gamma' x.1 y.1

end
end StatMech.Universality
