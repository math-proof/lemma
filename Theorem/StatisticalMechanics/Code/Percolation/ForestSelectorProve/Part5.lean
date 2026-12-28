module
import all Def.StatisticalMechanics.Code.Percolation.BurtonKeaneUniqueness
import all Def.StatisticalMechanics.Code.Percolation.ForestSelectorProve.Part4
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Lattice.HypercubicLattice.Part5
public import Theorem.StatisticalMechanics.Code.Lattice.BoxSurfaceVolume.Part5
public import Def.StatisticalMechanics.Code.Lattice.Clusters.Part7
public import Theorem.StatisticalMechanics.Code.Percolation.BurtonKeane.Part5
public import Theorem.StatisticalMechanics.Code.Percolation.BurtonKeaneUniqueness.Part3
public import Theorem.StatisticalMechanics.Code.Percolation.BurtonKeaneMerge.Part4
public import Theorem.StatisticalMechanics.Code.Percolation.TrifurcationCount.Part6
public import Theorem.StatisticalMechanics.Code.Percolation.BurtonKeaneClose2.Part3
public import Theorem.StatisticalMechanics.Code.Percolation.DisjointArmEndsClose.Part2
public import Theorem.StatisticalMechanics.Code.Percolation.DisjointArmEndsProve.Part5
public import Theorem.StatisticalMechanics.Code.Percolation.DisjointArmEndsProve2.Part3
public import Theorem.StatisticalMechanics.Code.Percolation.DisjointArmEndsFinal.Part2
public import Theorem.StatisticalMechanics.Code.Percolation.PrivateArmProve.Part2
public import Theorem.StatisticalMechanics.Code.Percolation.BKForestLib.Part6
public import Def.StatisticalMechanics.Code.Percolation.ForestSelectorProve.Part4
open Set SimpleGraph Finset MeasureTheory
open scoped BigOperators ENNReal NNReal
open StatMech.Lattice StatMech.ConfigSpace


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Percolation/ForestSelectorProve.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Percolation

variable {d : ℕ}


theorem fsp_armWitness_inArm (ω : ConfigSpace (Sym2 (Site d))) {x v : Site d}
    (hxv : Connected d ω x v) (hne : x ≠ v) :
    Connected d (removeSite x ω) (fsp_armWitness ω x v) v := by
  classical
  rw [fsp_armWitness, dif_pos ⟨hxv, hne⟩]
  exact (fsp_inSomeArm_of_connected ω hxv hne).choose_spec.2


theorem fsp_armWitness_adj (ω : ConfigSpace (Sym2 (Site d))) {x v : Site d}
    (hxv : Connected d ω x v) (hne : x ≠ v) :
    (openSubgraph d ω).Adj x (fsp_armWitness ω x v) := by
  classical
  rw [fsp_armWitness, dif_pos ⟨hxv, hne⟩]
  exact (fsp_inSomeArm_of_connected ω hxv hne).choose_spec.1


end Percolation
end StatMech
