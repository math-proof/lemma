module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Lattice.HypercubicLattice.Part5
public import Def.StatisticalMechanics.Code.Lattice.Clusters.Part7
public import Theorem.StatisticalMechanics.Code.Percolation.BurtonKeane.Part5
public import Theorem.StatisticalMechanics.Code.Percolation.BurtonKeaneUniqueness.Part3
public import Theorem.StatisticalMechanics.Code.Percolation.OpenSpanningForestClose.Part4
public import Theorem.StatisticalMechanics.Code.Percolation.CanonForestCount
public import Theorem.StatisticalMechanics.Code.Percolation.CanonicalTrifCount.Part4
public import Theorem.StatisticalMechanics.Code.Walls.bc51armforest.Part5
public import Theorem.StatisticalMechanics.Code.Lattice.JordanEnclosureDuality.Part4
public import Theorem.StatisticalMechanics.Code.Lattice.EulerFaces2.Part2
public import Theorem.StatisticalMechanics.Code.Walls.bc52jordanbridge
open Set SimpleGraph Finset
open StatMech StatMech.Lattice StatMech.ConfigSpace
set_option linter.style.longLine false
set_option maxRecDepth 4000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/bc52jordanbridge.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech.Percolation

variable {d : ℕ}


namespace Bc52Witness

@[expose]
def thetaRel (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨      
  (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨      
  (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨      
  (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3)        

end Bc52Witness
end StatMech.Walls
