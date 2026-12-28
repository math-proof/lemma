module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Lattice.HypercubicLattice.Part5
public import Theorem.StatisticalMechanics.Code.Lattice.BoxSurfaceVolume.Part5
public import Def.StatisticalMechanics.Code.Lattice.Clusters.Part7
public import Theorem.StatisticalMechanics.Code.Percolation.BurtonKeane.Part5
public import Theorem.StatisticalMechanics.Code.Percolation.BurtonKeaneUniqueness.Part3
public import Theorem.StatisticalMechanics.Code.Percolation.TrifurcationCount.Part6
public import Theorem.StatisticalMechanics.Code.Percolation.BurtonKeaneClose.Part2
public import Theorem.StatisticalMechanics.Code.Percolation.ForestLeafCountClose.Part4
public import Theorem.StatisticalMechanics.Code.Percolation.SingleLeafHallClose.Part2
public import Theorem.StatisticalMechanics.Code.Percolation.BoundaryPruningClose.Part2
public import Theorem.StatisticalMechanics.Code.Percolation.BKSpanningTreeClose.Part2
public import Theorem.StatisticalMechanics.Code.Percolation.OpenSpanningForestClose.Part2
open Set SimpleGraph Finset MeasureTheory
open scoped BigOperators ENNReal NNReal
open StatMech.Lattice StatMech.ConfigSpace


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Percolation/OpenSpanningForestClose.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Percolation

variable {d : ℕ}


namespace OsfDoubleStar

@[expose]
def jdsAdj (a b : Fin 8) : Bool :=
  match a, b with
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 2, 0 | 3, 0 => true
  | 4, 5 | 4, 6 | 4, 7 | 5, 4 | 6, 4 | 7, 4 => true
  | 0, 4 | 4, 0 => true
  | _, _ => false


@[expose]
def jdsG : SimpleGraph (Fin 8) := SimpleGraph.fromRel (fun a b => jdsAdj a b = true)

end OsfDoubleStar
end Percolation
end StatMech
