module
import all Abbrev.StatisticalMechanics.Code.FK.PeriodicPlanarGraph.Part2
import all Def.StatisticalMechanics.Code.FK.PeriodicPlanarGraph.Part14
import all Def.StatisticalMechanics.Code.FK.PeriodicPlanarGraph.Part15
public import Theorem.StatisticalMechanics.Code.FK.InfiniteVolume.Part7
public import Theorem.StatisticalMechanics.Code.Lattice.PlanarTopology.Part4
public import Def.StatisticalMechanics.Code.FK.PeriodicPlanarGraph.Part15
open Finset Set SimpleGraph
open MeasureTheory


public section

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


@[simp] theorem hexagonalGraph_adj (u v : HexVertex) :
    hexagonalGraph.Adj u v ↔ hexagonalAdj u v := Iff.rfl

end PeriodicPlanar
end FK
end StatMech
