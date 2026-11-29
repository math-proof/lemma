module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_3.Part2
public import Theorem.Nat.All.of.All_Nat_induction
public import Theorem.Nat.Mul.eq.AddMul
public import Lemma.Nat.Mul0.eq.Zero
public import Theorem.Nat.AddEqAdd
public import Theorem.Nat.Eq_Add0
open Chapter2 hiding Nat
open Chapter2.Nat
open Nat


public section

/--
[Nat.mul_one](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_3.lean)
-/
@[path]
private lemma main
  {m: Chapter2.Nat} :
-- imply
  m * 1 = m :=
-- proof
  by
    revert m
    apply All.of.All_Nat_induction
    · rw [Mul0.eq.Zero]
    intro m ih
    rw [Mul.eq.AddMul, ih]
    have hone : (1 : Chapter2.Nat) = 0++ := rfl
    rw [hone, AddEqAdd, Eq_Add0]


-- created on 2026-10-22
-- updated on 2026-11-29
