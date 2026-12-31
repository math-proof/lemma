module
import all Def.StatisticalMechanics.Code.Walls.bc83genuinetrif
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Walls.bc81gncutae
public import Theorem.StatisticalMechanics.Code.Walls.bc78mergedichotomy
public import Theorem.StatisticalMechanics.Code.Walls.bc73sublattice.Part5
public import Def.StatisticalMechanics.Code.Walls.bc83genuinetrif
open Set SimpleGraph Finset MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal
open StatMech StatMech.Lattice StatMech.ConfigSpace
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false
set_option maxRecDepth 4000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/bc83genuinetrif.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech.Percolation

variable {d : ℕ}


theorem bc83_genuineTrif_iff_coarse (ω : ConfigSpace (Sym2 (Site d))) (L : ℕ) (y : Site d) :
    bc83_genuineTrif ω L y ↔ bc61_IsCoarseTrifurcation ω L y :=
  (bc67_coarseTrif_is_G_n_trifurcation ω L y).symm


end StatMech.Walls
