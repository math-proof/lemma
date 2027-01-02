module
import all Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part49
import all Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part4
public import Theorem.StatisticalMechanics.Code.Universality.RSWGapSymmetry.Part4
public import Theorem.StatisticalMechanics.Code.Universality.RSWExtremalTraceContact
public import Theorem.StatisticalMechanics.Code.Universality.RSWExtremalSelectionObstruction
public import Theorem.StatisticalMechanics.Code.BeffaraDC.PlanarFKDuality.Part6
public import Theorem.StatisticalMechanics.Code.FK.MonoBC.Part4
public import Theorem.StatisticalMechanics.Code.FK.OffCentreDomination.Part13
public import Theorem.StatisticalMechanics.Code.FK.WeightedParameterMonotoneClosed
public import Theorem.StatisticalMechanics.Code.FrontierD.FKBoundarySingleMerge
public import Theorem.StatisticalMechanics.Code.Lattice.PeierlsHoleFreeBoundary.Part4
public import Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part49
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

@[simp] theorem rlc_connectorRightAnchor_onRight {n : Int}
    (gamma : RlcRightDiagonalPath n) :
    rlc_connectorOnRight gamma (rlc_connectorRightAnchor gamma) :=
  rlc_path_start_mem_vertices gamma.1

@[simp] theorem rlc_connectorLeftAnchor_onLeft {n : Int}
    (gamma' : RlcLeftDiagonalPath n) :
    rlc_connectorOnLeft gamma' (rlc_connectorLeftAnchor gamma') :=
  rlc_connector_path_end_mem_vertices gamma'.1


end
end StatMech.Universality
