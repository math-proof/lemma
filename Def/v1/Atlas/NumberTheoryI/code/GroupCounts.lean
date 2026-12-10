/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/GroupCounts.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Abbrev.v1.Atlas.NumberTheoryI.code.GroupCounts

@[expose] public section

open scoped Classical


namespace GroupCounts

section Z2Z4

theorem natcard_G₂₄ : Nat.card G₂₄ = 16 := by
  rw [Nat.card_eq_fintype_card]
  simp [G₂₄]

theorem G₂₄_inv_eq_self (a : G₂₄) : a⁻¹ = a := by
  apply inv_eq_of_mul_eq_one_right
  exact Multiplicative.toAdd.injective (by
    change Multiplicative.toAdd (a * a) = Multiplicative.toAdd 1
    simp only [toAdd_mul, toAdd_one]
    fin_cases a <;> decide)

noncomputable def subgroupToFinset₂₄ (H : Subgroup G₂₄) : Finset G₂₄ :=
  Finset.univ.filter (· ∈ H)

end Z2Z4
end GroupCounts
