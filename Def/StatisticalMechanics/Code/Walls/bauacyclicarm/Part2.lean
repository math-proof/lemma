module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Walls.blfboundaryleaf.Part3
public import Theorem.StatisticalMechanics.Code.Walls.bauacyclicarm.Part2
open Set SimpleGraph Finset MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal
open StatMech StatMech.Lattice StatMech.ConfigSpace
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/bauacyclicarm.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech.Percolation


@[expose] def bau_star : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0,1), s(0,2), s(0,3)}

end StatMech.Walls
