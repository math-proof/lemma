module
import all Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part26
import all Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part25
public import Theorem.StatisticalMechanics.Code.Universality.RSWGapSymmetry.Part4
public import Theorem.StatisticalMechanics.Code.Universality.RSWExtremalTraceContact
public import Theorem.StatisticalMechanics.Code.Universality.RSWExtremalSelectionObstruction
public import Theorem.StatisticalMechanics.Code.BeffaraDC.PlanarFKDuality.Part6
public import Theorem.StatisticalMechanics.Code.FK.MonoBC.Part4
public import Theorem.StatisticalMechanics.Code.FK.OffCentreDomination.Part13
public import Theorem.StatisticalMechanics.Code.FK.WeightedParameterMonotoneClosed
public import Theorem.StatisticalMechanics.Code.FrontierD.FKBoundarySingleMerge
public import Theorem.StatisticalMechanics.Code.Lattice.PeierlsHoleFreeBoundary.Part4
public import Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part26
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

theorem rlc_connectorComponentWiring_eq_bot_of_oneAttachment {n : Int}
    (H : SimpleGraph (RlcConnectorVertex n))
    (hattach : RlcConnectorExteriorOneAttachment H) :
    rlc_connectorComponentWiring H = ⊥ := by
  ext x y
  constructor
  · intro hxy
    exact (hxy.1 (hattach hxy.2)).elim
  · intro hbot
    exact hbot.elim


end
end StatMech.Universality
