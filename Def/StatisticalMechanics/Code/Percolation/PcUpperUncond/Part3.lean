module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Percolation.Theta
public import Theorem.StatisticalMechanics.Code.Percolation.PcNontrivial.Part4
public import Theorem.StatisticalMechanics.Code.Percolation.PcUpper.Part2
public import Theorem.StatisticalMechanics.Code.Lattice.PlanarTopology.Part4
public import Theorem.StatisticalMechanics.Code.Lattice.JordanEnclosure.Part6
public import Theorem.StatisticalMechanics.Code.Lattice.CrossingParity.Part2
public import Theorem.StatisticalMechanics.Code.Percolation.PcUpperUncond.Part3
open MeasureTheory Filter Topology Finset Set SimpleGraph
open scoped NNReal ENNReal BigOperators


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Percolation/PcUpperUncond.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Percolation

open StatMech.Lattice


open Classical in


noncomputable def cyclesAtLen (ℓ : ℕ) :
    Finset (Σ u : Site 2, (hypercubicLattice 2).Walk u u) :=
  (anchorFinset ℓ).sigma
    (fun u => ((hypercubicLattice 2).finsetWalkLength ℓ u u).filter (·.IsCycle))

end Percolation
end StatMech
