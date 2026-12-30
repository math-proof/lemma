module
import all Def.StatisticalMechanics.Code.FK.PeriodicPlanarCriticalReduction
public import Theorem.StatisticalMechanics.Code.FK.PeriodicPlanarThermodynamicDuality.Part2
public import Def.StatisticalMechanics.Code.FK.PeriodicPlanarCriticalReduction
open MeasureTheory Set SimpleGraph


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/PeriodicPlanarCriticalReduction.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace FK

namespace PeriodicPlanar

open BeffaraDC

variable {V W : Type*} [DecidableEq V] [DecidableEq W]


@[simp] theorem PeriodicGraph.openSubgraph_adj
    (P : PeriodicGraph V) (omega : ConfigSpace (Sym2 V)) (x y : V) :
    (P.openSubgraph omega).Adj x y ↔
      P.graph.Adj x y ∧ omega s(x, y) = true :=
  Iff.rfl


end PeriodicPlanar
end FK
end StatMech
