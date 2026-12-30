module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.NumberTheoryI.code.GroupCounts.Part8
open GroupCounts
open scoped Classical


public section

namespace GroupCounts

/--
[subgroupToFinset₂₄_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/GroupCounts.lean)
-/
theorem subgroupToFinset₂₄_mem (H : Subgroup G₂₄) (g : G₂₄) :
  g ∈ subgroupToFinset₂₄ H ↔ g ∈ H := by
  unfold subgroupToFinset₂₄; simp [Finset.mem_filter]

end GroupCounts

namespace GroupCounts

/--
[subgroupToFinset₂₄_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/GroupCounts.lean)
-/
theorem subgroupToFinset₂₄_card (H : Subgroup G₂₄) :
  (subgroupToFinset₂₄ H).card = Nat.card H := by
  rw [Nat.card_eq_fintype_card, subgroupToFinset₂₄, Fintype.card_of_subtype]
  intro x; simp

end GroupCounts

namespace GroupCounts

/--
[subgroupToFinset₂₄_is_carrier](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/GroupCounts.lean)
-/
theorem subgroupToFinset₂₄_is_carrier (H : Subgroup G₂₄) :
  (1 : G₂₄) ∈ subgroupToFinset₂₄ H ∧
  (∀ a ∈ subgroupToFinset₂₄ H, ∀ b ∈ subgroupToFinset₂₄ H,
    a * b ∈ subgroupToFinset₂₄ H) := by
  constructor
  · rw [subgroupToFinset₂₄_mem]; exact H.one_mem
  · intro a ha b hb
    rw [subgroupToFinset₂₄_mem] at ha hb ⊢; exact H.mul_mem ha hb

end GroupCounts

namespace GroupCounts

/--
[round_trip_finset₂₄](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/GroupCounts.lean)
-/
theorem round_trip_finset₂₄ (s : Finset G₂₄) (h1 : (1 : G₂₄) ∈ s)
  (hmul : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) :
  subgroupToFinset₂₄ (finsetToSubgroup₂₄ s h1 hmul) = s := by
  ext g; rw [subgroupToFinset₂₄_mem]; simp [finsetToSubgroup₂₄]

end GroupCounts

namespace GroupCounts

/--
[round_trip_subgroup₂₄](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/GroupCounts.lean)
-/
theorem round_trip_subgroup₂₄ (H : Subgroup G₂₄) :
  finsetToSubgroup₂₄ (subgroupToFinset₂₄ H)
    (subgroupToFinset₂₄_is_carrier H).1
    (subgroupToFinset₂₄_is_carrier H).2 = H := by
  apply Subgroup.ext; intro g
  simp [finsetToSubgroup₂₄, subgroupToFinset₂₄_mem]

end GroupCounts

namespace GroupCounts

/--
[subgroupToFinset₄₃_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/GroupCounts.lean)
-/
theorem subgroupToFinset₄₃_injective :
  Function.Injective subgroupToFinset₄₃ := by
  intro H₁ H₂ h; apply Subgroup.ext; intro g
  rw [← subgroupToFinset₄₃_mem H₁, ← subgroupToFinset₄₃_mem H₂, h]

end GroupCounts

namespace GroupCounts

/--
[natcard_G₄₃](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/GroupCounts.lean)
-/
theorem natcard_G₄₃ : Nat.card G₄₃ = 64 := by
  rw [Nat.card_eq_fintype_card]; decide

end GroupCounts

end
