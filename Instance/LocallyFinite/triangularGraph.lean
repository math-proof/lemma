module
public import Theorem.StatisticalMechanics.Code.FK.InfiniteVolume.Part7
public import Theorem.StatisticalMechanics.Code.Lattice.PlanarTopology.Part4
public import Theorem.StatisticalMechanics.Code.FK.PeriodicPlanarGraph.Part10
open Finset Set SimpleGraph
open MeasureTheory


public section
noncomputable section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarGraph.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace FK

namespace PeriodicPlanar

open Lattice


variable {V : Type*} [DecidableEq V]



noncomputable instance triangularGraph_locallyFinite :
    SimpleGraph.LocallyFinite triangularGraph := fun x =>
  Fintype.ofFinset (Finset.univ.image (triangularNeighbor x)) (by
    intro y
    rw [SimpleGraph.mem_neighborSet]
    exact ⟨(fun hy => by
        rw [Finset.mem_image] at hy
        obtain ⟨ib, _, rfl⟩ := hy
        exact triangular_adj_neighbor x ib),
      triangular_mem_candidates_of_adj⟩)

end PeriodicPlanar
end FK
end StatMech
