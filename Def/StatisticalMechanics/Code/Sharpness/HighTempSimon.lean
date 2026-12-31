module
public import Theorem.StatisticalMechanics.Code.Sharpness.HighTempSwitching.Part4
open Finset SimpleGraph
open scoped BigOperators symmDiff


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Sharpness/HighTempSimon.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Sharpness

open Ising

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]


def highTempInternalEdges (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (edgeInside S)

end Sharpness
end StatMech
