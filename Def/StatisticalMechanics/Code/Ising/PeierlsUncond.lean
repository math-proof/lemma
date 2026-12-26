module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Ising.PeierlsFull.Part3
public import Theorem.StatisticalMechanics.Code.Lattice.CrossingParity.Part2
public import Theorem.StatisticalMechanics.Code.Lattice.FaceRegion.Part3
open MeasureTheory Filter Topology Finset SimpleGraph
open scoped BigOperators ENNReal


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Ising/PeierlsUncond.lean -/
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


noncomputable def flipOnSet (K : Set (Site d)) (σ : ConfigSpace (Site d)) :
    ConfigSpace (Site d) :=
  fun x => if x ∈ K then !(σ x) else σ x

end Ising
end StatMech
