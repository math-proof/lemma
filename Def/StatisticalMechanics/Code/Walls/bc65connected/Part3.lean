module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Walls.bc64coarseembed.Part5
public import Theorem.StatisticalMechanics.Code.Percolation.CanonForestCount
public import Instance.StatisticalMechanics.Code.Walls.bc65connected
open Set SimpleGraph Finset MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal
open StatMech StatMech.Lattice StatMech.ConfigSpace
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 4000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/bc65connected.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech.Percolation

variable {d : ℕ}


@[expose]
def bc65_cat2G : SimpleGraph (Fin 6) := SimpleGraph.fromRel bc65_cat2E

end StatMech.Walls
