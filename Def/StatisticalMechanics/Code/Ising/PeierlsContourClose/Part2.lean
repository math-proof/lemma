module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Ising.PeierlsUncond.Part11
public import Theorem.StatisticalMechanics.Code.Ising.PeierlsContourClose.Part2
open MeasureTheory Filter Topology Finset SimpleGraph
open scoped BigOperators ENNReal


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Ising/PeierlsContourClose.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Ising

open StatMech.Lattice

attribute [local instance] Classical.propDecidable

variable {d : ℕ}


def pcc_rayS (c : Fin d) (j : ℕ) : Site d := fun i => if i = c then (j : ℤ) else 0


end Ising
end StatMech
