module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Ising.TwoReplica.Part5
open Finset Classical
open scoped symmDiff BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Ising/TwoReplica.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Ising

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (E : Finset (Sym2 V))


@[expose]
def reflect (m : Current V) (P : Finset (Sym2 V)) (n : Current V) : Current V :=
  fun e => if e ∈ P then m e - n e else n e

end Ising
end StatMech
