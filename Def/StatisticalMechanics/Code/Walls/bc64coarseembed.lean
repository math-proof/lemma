module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Walls.bc63coarseforest.Part2
public import Theorem.StatisticalMechanics.Code.Walls.bc64coarseembed
open Set SimpleGraph Finset MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal
open StatMech StatMech.Lattice StatMech.ConfigSpace
set_option linter.style.longLine false
set_option maxRecDepth 4000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/bc64coarseembed.lean -/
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
def bc64_starE (i j : Fin 4) : Prop := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)

end StatMech.Walls
