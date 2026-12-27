module
public import Mathlib
public import Instance.Analysis.Section_2_3_api


@[expose] public section

/-!
# Analysis I, Chapter 2 epilogue: Isomorphism with the Mathlib natural numbers

In this (technical) epilogue, we show that the "Chapter 2" natural numbers {name}`Chapter2.Nat` are
isomorphic in various senses to the standard natural numbers {lean}`ℕ`.

After this epilogue, {name}`Chapter2.Nat` will be deprecated, and we will instead use the standard
natural numbers {lean}`ℕ` throughout.  In particular, one should use the full Mathlib API for {lean}`ℕ` for
all subsequent chapters, in lieu of the {name}`Chapter2.Nat` API.

Filling the sorries here requires both the {name}`Chapter2.Nat` API and the Mathlib API for the standard
natural numbers {lean}`ℕ`.  As such, they are excellent exercises to prepare you for the aforementioned
transition.

In second half of this section we also give a fully axiomatic treatment of the natural numbers
via the Peano axioms. The treatment in the preceding three sections was only partially axiomatic,
because we used a specific construction {name}`Chapter2.Nat` of the natural numbers that was an inductive
type, and used that inductive type to construct a recursor.  Here, we give some exercises to show
how one can accomplish the same tasks directly from the Peano axioms, without knowing the specific
implementation of the natural numbers.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/
/-- Converting a Chapter 2 natural number to a Mathlib natural number. -/
abbrev Chapter2.Nat.toNat (n : Chapter2.Nat) : ℕ := match n with
  | zero => 0
  | succ n' => n'.toNat + 1

/-- The conversion is a bijection. Here we use the existing capability (from Section 2.1) to map
the Mathlib natural numbers to the Chapter 2 natural numbers. -/
abbrev Chapter2.Nat.equivNat : Chapter2.Nat ≃ ℕ where
  toFun := toNat
  invFun n := (n:Chapter2.Nat)
  left_inv n := by
    induction' n with n hn; rfl
    simp [hn]
    rw [Chapter2.Nat.add_comm, Chapter2.Nat.one_add]
  right_inv n := by
    induction' n with n hn; rfl
    change ((↑(n + 1) : Chapter2.Nat).toNat) = n + 1
    rw [Nat.cast_add, Nat.cast_one, Chapter2.Nat.add_comm, Chapter2.Nat.one_add]
    change ((n : Chapter2.Nat).toNat + 1) = n + 1
    change (n : Chapter2.Nat).toNat = n at hn
    rw [hn]

abbrev Chapter2.Nat.equivNat_ordered_ring : Chapter2.Nat ≃+*o ℕ := by
  have hadd (a b : Chapter2.Nat) : equivNat (a + b) = equivNat a + equivNat b := by
    apply equivNat.symm.injective
    simp only [Equiv.symm_apply_apply]
    change a + b = ((equivNat a + equivNat b : ℕ) : Chapter2.Nat)
    rw [Nat.cast_add]
    change a + b = equivNat.symm (equivNat a) + equivNat.symm (equivNat b)
    rw [equivNat.symm_apply_apply, equivNat.symm_apply_apply]
  refine { toEquiv := equivNat, map_add' := hadd, map_mul' := ?_, map_le_map_iff' := ?_ }
  · intro a b
    change equivNat (a * b) = equivNat a * equivNat b
    apply equivNat.symm.injective
    simp only [Equiv.symm_apply_apply]
    change a * b = ((equivNat a * equivNat b : ℕ) : Chapter2.Nat)
    rw [Nat.cast_mul]
    change a * b = equivNat.symm (equivNat a) * equivNat.symm (equivNat b)
    rw [equivNat.symm_apply_apply, equivNat.symm_apply_apply]
  · intro a b
    change equivNat a ≤ equivNat b ↔ a ≤ b
    rw [Chapter2.Nat.le_iff]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
      refine ⟨equivNat.symm c, equivNat.injective ?_⟩
      rw [hadd, equivNat.apply_symm_apply, hc]
    · rintro ⟨c, rfl⟩
      rw [hadd]
      exact Nat.le_add_right _ _

