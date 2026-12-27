module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Walls.bc113boundaryforest.Part4
open Set SimpleGraph Finset
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxRecDepth 4000


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/bc113boundaryforest.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

variable {V : Type*} [Fintype V] [DecidableEq V]


def bc113_HasChild (G : SimpleGraph V) (B : V → Prop) (hreach : bc113_ReachesB G B) : Prop :=
  ∀ v, ¬ B v → ∃ w, (bc113_bForest G B hreach).Adj v w ∧ bc113_toB G B v < bc113_toB G B w


end StatMech.Walls
