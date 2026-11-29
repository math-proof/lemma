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
public import Theorem.Nat.Le.of.Lt_Nat_le_of_lt
public import Theorem.Nat.Ne_Nat_ne_of_lt

public section

open Chapter2 hiding Nat
open Chapter2.Nat
open Nat


/--
[Nat.not_lt_of_gt](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private theorem main
  {a b:Chapter2.Nat} :
-- imply
  a < b ∧ a > b → False :=
-- proof
  by
    intro h
    obtain ⟨d, hd⟩ := Le.of.Lt_Nat_le_of_lt h.1
    obtain ⟨e, he⟩ := Le.of.Lt_Nat_le_of_lt h.2
    have assoc : ∀ x y z : Chapter2.Nat, (x + y) + z = x + (y + z) := by
      intro x y z
      revert x
      apply All.of.All_Nat_induction
      · rw [Eq0Add, Eq0Add]
      intro x ih
      rw [Eq_Add, Eq_Add, ih, ← Eq_Add]
    have hsum : a + (d + e) = a + 0 := by
      rw [← assoc, ← hd, he, Eq_Add0]
    obtain ⟨hd0, _⟩ := Eq_0.Eq_0.of.EqAdd_0 (Eq.of.Add hsum)
    have hb : b = a := by rw [hd, hd0, Eq_Add0]
    exact Ne_Nat_ne_of_lt h.1 hb.symm


-- created on 2026-10-22
-- updated on 2026-11-29
