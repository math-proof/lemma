module
import all Abbrev.StatisticalMechanics.Code.FK.InfiniteVolume
import all Def.StatisticalMechanics.Code.FK.WiredDomChain.Part2
public import Mathlib
public import Theorem.StatisticalMechanics.Code.FK.InducedBC.Part11
public import Theorem.StatisticalMechanics.Code.FK.WiredBoxLimit.Part2
public import Theorem.StatisticalMechanics.Code.FK.BoxTailLimit
public import Theorem.StatisticalMechanics.Code.FK.IvProperties
public import Theorem.StatisticalMechanics.Code.FK.TailLimit.Part2
public import Theorem.StatisticalMechanics.Code.IsingFK.MagPercoIdBox.Part3
public import Theorem.StatisticalMechanics.Code.Foundations.MonotoneLimit
public import Theorem.StatisticalMechanics.Code.Percolation.SubcriticalDecay.Part2
public import Def.StatisticalMechanics.Code.FK.WiredDomChain.Part2
open MeasureTheory Filter Topology SimpleGraph
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/WiredDomChain.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace FK

open StatMech.Lattice StatMech.IsingFK StatMech.Percolation

variable {d : ℕ}


theorem edgeIncl_innerEdgeLE (d : ℕ) {n m : ℕ} (h : n ≤ m) (e : Sym2 (boxVerts d n)) :
    edgeIncl d m (innerEdgeLE d h e) = edgeIncl d n e := by
  unfold edgeIncl innerEdgeLE boxVertInclLE
  rw [Sym2.map_map]
  rfl


end FK
end StatMech
