module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Onsager.ShermanLoop
public import Theorem.StatisticalMechanics.Code.Onsager.ShermanLemma4.Part3
public import Theorem.StatisticalMechanics.Code.Onsager.ShermanLemma4Return.Part2


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Onsager/ShermanLemma4Return.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Onsager

open Matrix BigOperators Finset Complex

set_option linter.unusedSectionVars false

section FirstReturn

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ} [NeZero n]


def ons_rootedAvoiding (e : E) (rev : E → E) : Finset (Fin n → E) :=
  {v ∈ (Finset.univ : Finset (Fin n → E)) | v 0 = e ∧ (∀ k : Fin n, v k ≠ rev e)}


end FirstReturn
end StatMech.Onsager
