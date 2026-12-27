module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Sharpness.RandomCurrent.Part10
open SimpleGraph Finset
set_option linter.unusedSectionVars false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Sharpness/BackboneProps.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Sharpness

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]


variable {H : SimpleGraph V}


@[expose]
def walkDeg {a b : V} (p : H.Walk a b) (x : V) : ℕ :=
  (p.edges.filter (fun e => x ∈ e)).length


end Sharpness
end StatMech
