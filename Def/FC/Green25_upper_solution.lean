/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/FC/Green25_upper_solution.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib

@[expose] public section

open Asymptotics Filter Finset

/-- The restricted sumset of `S`: the sums of two distinct elements of `S`.
    Ported from `MathlibExt.restrictedSumset` (atlas-lean), which the Atlas source of this
    file depends on and current Mathlib no longer provides. -/
def Finset.restrictedSumset {α : Type*} [Add α] [DecidableEq α] (S : Finset α) : Finset α :=
  S.offDiag.image fun p => p.1 + p.2

namespace Green25

def Property25 (k N : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ N ∧
  ∀ P : Finpartition (Icc 1 N), #P.parts = k →
  10 * #(P.parts.biUnion Finset.restrictedSumset) ≥ N


noncomputable def bestUpper (N : ℕ) : ℝ := (N : ℝ) / Real.log N


def candidate25 (N : ℕ) : ℕ :=
  max 1 (N / (Nat.log 2 N) ^ 2)


end Green25
