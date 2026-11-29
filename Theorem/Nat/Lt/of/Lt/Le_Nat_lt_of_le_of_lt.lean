module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2.Part2
public import Theorem.Nat.All.of.All_Nat_induction
public import Theorem.Nat.Eq0Add
public import Theorem.Nat.Eq_Add
public import Theorem.Nat.Eq_Add0
public import Theorem.Nat.Eq.of.Add
public import Theorem.Nat.Eq_0.Eq_0.of.EqAdd_0
public import Theorem.Nat.Le.is.Any_Eq_Add
public import Theorem.Nat.Lt.is.Any_Eq_AddAndNe

public section

open Chapter2 hiding Nat
open Chapter2.Nat
open Nat


/--
[Nat.lt_of_le_of_lt](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private theorem main
  {a b c : Chapter2.Nat}
-- given
  (hab: a ≤ b)
  (hbc: b < c) :
-- imply
  a < c :=
-- proof
  by
    rw [Le.is.Any_Eq_Add] at hab
    rw [Lt.is.Any_Eq_AddAndNe] at hbc ⊢
    obtain ⟨d, hd⟩ := hab
    obtain ⟨⟨e, he⟩, hne⟩ := hbc
    refine ⟨⟨d + e, ?_⟩, ?_⟩
    · have assoc : ∀ x y z : Chapter2.Nat, (x + y) + z = x + (y + z) := by
        intro x y z
        revert x
        apply All.of.All_Nat_induction
        · rw [Eq0Add, Eq0Add]
        intro x ih
        rw [Eq_Add, Eq_Add, ih, ← Eq_Add]
      rw [he, hd, assoc]
    · rintro rfl
      have assoc : ∀ x y z : Chapter2.Nat, (x + y) + z = x + (y + z) := by
        intro x y z
        revert x
        apply All.of.All_Nat_induction
        · rw [Eq0Add, Eq0Add]
        intro x ih
        rw [Eq_Add, Eq_Add, ih, ← Eq_Add]
      have hsum : a + (d + e) = a + 0 := by
        rw [← assoc, ← hd, ← he, Eq_Add0]
      obtain ⟨hd0, _⟩ := Eq_0.Eq_0.of.EqAdd_0 (Eq.of.Add hsum)
      exact hne (by rw [hd, hd0, Eq_Add0])


-- created on 2026-10-22
-- updated on 2026-11-29
