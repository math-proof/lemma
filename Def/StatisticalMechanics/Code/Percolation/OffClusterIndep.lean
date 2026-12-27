module
public import Theorem.StatisticalMechanics.Code.Percolation.Exploration.Part5
public import Theorem.StatisticalMechanics.Code.Percolation.SubcriticalDecay.Part2
public import Theorem.StatisticalMechanics.Code.Percolation.SubcriticalDecayFull.Part2
public import Theorem.StatisticalMechanics.Code.Percolation.DctDifferentialFull.Part2
public import Theorem.StatisticalMechanics.Code.Percolation.LastExit.Part2
public import Theorem.StatisticalMechanics.Code.Percolation.OffClusterIndep
open MeasureTheory Set SimpleGraph
open scoped NNReal ENNReal


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Percolation/OffClusterIndep.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Percolation

open StatMech.Lattice


variable {d : ℕ}


@[expose]
noncomputable def boxFinsetOC (d n : ℕ) : Finset (Site d) := (box_finite d n).toFinset

end Percolation
end StatMech
