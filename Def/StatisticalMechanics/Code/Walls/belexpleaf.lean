module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Walls.bpeprobcount.Part2
public import Theorem.StatisticalMechanics.Code.Walls.bc120closure
public import Theorem.StatisticalMechanics.Code.Walls.belexpleaf
open Set SimpleGraph Finset MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal
open StatMech StatMech.Lattice StatMech.ConfigSpace
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/belexpleaf.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech.Percolation

variable {d : ℕ}


def bel_leafOpenCount (F : Finset (Sym2 (Site d))) (ω : ConfigSpace (Sym2 (Site d))) : ℕ :=
  (F.filter (fun e => ω e = true)).card


end StatMech.Walls
