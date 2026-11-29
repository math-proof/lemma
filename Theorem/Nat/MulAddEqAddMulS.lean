module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_3.Part2
public import Theorem.Nat.All.of.All_Nat_induction
public import Lemma.Nat.Mul0.eq.Zero
public import Theorem.Nat.Mul.eq.AddMul
public import Theorem.Nat.Eq0Add
open Chapter2 hiding Nat
open Chapter2.Nat
open Nat


public section

/--
[Nat.mul_add](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_3.lean)
-/
@[path]
private theorem main
  {a b c: Chapter2.Nat} :
-- imply
  a * (b + c) = a * b + a * c :=
-- proof
  by
    revert a
    apply All.of.All_Nat_induction
    · rw [Mul0.eq.Zero, Mul0.eq.Zero, Mul0.eq.Zero, Eq0Add]
    intro a ih
    rw [Mul.eq.AddMul, Mul.eq.AddMul, Mul.eq.AddMul, ih]
    ac_rfl


-- created on 2026-10-22
-- updated on 2026-11-29
