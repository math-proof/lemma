module
import all Def.StatisticalMechanics.Code.Walls.bc112sepcontract.Part5
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Walls.bc110globalforest
public import Theorem.StatisticalMechanics.Code.Walls.bc106separated.Part3
public import Def.StatisticalMechanics.Code.Walls.bc112sepcontract.Part5
open Set SimpleGraph Finset MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal
open StatMech StatMech.Lattice StatMech.ConfigSpace
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false
set_option maxRecDepth 4000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/bc112sepcontract.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech.Percolation

variable {d : ℕ}


theorem bc112_starRel_symm (hd : 1 ≤ d) (ω : ConfigSpace (Sym2 (Site d))) (L R : ℕ) :
    Symmetric (bc112_starRel hd ω L R) := by
  rintro u v ⟨y, hy, k, hk, h⟩
  exact ⟨y, hy, k, hk, h.symm⟩


end StatMech.Walls
