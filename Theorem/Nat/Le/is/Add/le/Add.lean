module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2.Part2
public import Theorem.Nat.All.of.All_Nat_induction
public import Theorem.Nat.Eq0Add
public import Theorem.Nat.Eq_Add
public import Theorem.Nat.EqAddAdd
public import Theorem.Nat.Eq.of.Add
public import Theorem.Nat.Le.is.Any_Eq_Add

public section

open Chapter2 hiding Nat
open Chapter2.Nat
open Nat


/--
[Nat.add_le_add_right](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private theorem main
  {a b c:Chapter2.Nat} :
-- imply
  a ≤ b ↔ a + c ≤ b + c :=
-- proof
  by
    rw [Le.is.Any_Eq_Add, Le.is.Any_Eq_Add]
    have assoc : ∀ x y z : Chapter2.Nat, (x + y) + z = x + (y + z) := by
      intro x y z
      revert x
      apply All.of.All_Nat_induction
      · rw [Eq0Add, Eq0Add]
      intro x ih
      rw [Eq_Add, Eq_Add, ih, ← Eq_Add]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hk, assoc, EqAddAdd (n := k) (m := c), ← assoc]
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hshift : (a + k) + c = b + c := by
        rw [assoc, EqAddAdd (n := k) (m := c), ← assoc, ← hk]
      have hleft : c + (a + k) = c + b := by
        rw [EqAddAdd (n := c) (m := a + k), EqAddAdd (n := c) (m := b), hshift]
      exact (Eq.of.Add hleft).symm


-- created on 2026-10-22
-- updated on 2026-11-29
