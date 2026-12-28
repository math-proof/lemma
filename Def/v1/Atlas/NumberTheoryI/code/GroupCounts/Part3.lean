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
public import Theorem.v1.Atlas.NumberTheoryI.code.GroupCounts.Part2

@[expose] public section

open scoped Classical


namespace GroupCounts

section Z2Z4

noncomputable def subgroupIdx2Equiv :
    {H : Subgroup G₂₄ // H.index = 2} ≃
    {s : Finset G₂₄ // s ∈ subgroupCarriersIdx2} where
  toFun := fun ⟨H, hidx⟩ => ⟨subgroupToFinset₂₄ H, by
    rw [mem_subgroupCarriersIdx2]
    have hcarrier : (1 : G₂₄) ∈ subgroupToFinset₂₄ H ∧
        (∀ a ∈ subgroupToFinset₂₄ H, ∀ b ∈ subgroupToFinset₂₄ H,
          a * b ∈ subgroupToFinset₂₄ H) := by
      constructor
      · simp [subgroupToFinset₂₄]
      · intro a ha b hb
        simp [subgroupToFinset₂₄] at ha hb ⊢
        exact H.mul_mem ha hb
    have hcard : (subgroupToFinset₂₄ H).card = Nat.card H := by
      rw [Nat.card_eq_fintype_card, subgroupToFinset₂₄, Fintype.card_of_subtype]
      intro x; simp
    exact ⟨hcarrier.1, hcarrier.2, by
      rw [hcard, (index_eq_two_iff_card_eq_eight H).mp hidx]⟩⟩
  invFun := fun ⟨s, hs⟩ => by
    have hmem := (mem_subgroupCarriersIdx2 s).mp hs
    exact ⟨finsetToSubgroup₂₄ s hmem.1 hmem.2.1, by
      rw [index_eq_two_iff_card_eq_eight]
      have hrt : subgroupToFinset₂₄ (finsetToSubgroup₂₄ s hmem.1 hmem.2.1) = s := by
        ext g
        simp [subgroupToFinset₂₄, finsetToSubgroup₂₄]
      have hcard : (subgroupToFinset₂₄ (finsetToSubgroup₂₄ s hmem.1 hmem.2.1)).card =
          Nat.card (finsetToSubgroup₂₄ s hmem.1 hmem.2.1) := by
        rw [Nat.card_eq_fintype_card, subgroupToFinset₂₄, Fintype.card_of_subtype]
        intro x; simp
      rw [← hcard, hrt]
      exact hmem.2.2⟩
  left_inv := fun ⟨H, hidx⟩ => by
    simp only
    congr 1
    apply Subgroup.ext
    intro g
    simp [finsetToSubgroup₂₄, subgroupToFinset₂₄]
  right_inv := fun ⟨s, hs⟩ => by
    simp only
    congr 1
    ext g
    simp [subgroupToFinset₂₄, finsetToSubgroup₂₄]

end Z2Z4
end GroupCounts
