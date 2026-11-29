module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2.Part2
public import Theorem.Nat.All.of.All_Nat_induction
public import Theorem.Nat.Eq0Add
public import Theorem.Nat.Eq_Add

public section

open Chapter2 hiding Nat
open Chapter2.Nat
open Nat


/--
[Nat.le_trans](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private theorem main
  {a b c:Chapter2.Nat}
-- given
  (hab: a ≤ b)
  (hbc: b ≤ c) :
-- imply
  a ≤ c :=
-- proof
  by
    obtain ⟨d, hd⟩ := hab
    obtain ⟨e, he⟩ := hbc
    refine ⟨d + e, ?_⟩
    have assoc : ∀ x y z : Chapter2.Nat, (x + y) + z = x + (y + z) := by
      intro x y z
      revert x
      apply All.of.All_Nat_induction
      · rw [Eq0Add, Eq0Add]
      intro x ih
      rw [Eq_Add, Eq_Add, ih, ← Eq_Add]
    rw [he, hd, assoc]


-- created on 2026-10-22
-- updated on 2026-11-29
