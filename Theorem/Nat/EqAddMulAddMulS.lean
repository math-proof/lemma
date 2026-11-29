module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_3.Part2
public import Theorem.Nat.MulAddEqAddMulS
public import Theorem.Nat.All.of.All_Nat_induction
public import Theorem.Nat.Eq0Add
public import Theorem.Nat.Eq_Add
public import Theorem.Nat.Mul.eq.AddMul
public import Lemma.Nat.Mul0.eq.Zero
open Chapter2 hiding Nat
open Chapter2.Nat
open Nat


public section

/--
[Nat.add_mul](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_3.lean)
-/
@[path]
private theorem main
  {a b c: Chapter2.Nat} :
-- imply
  (a + b)*c = a*c + b*c :=
-- proof
  by
    revert a
    apply All.of.All_Nat_induction
    · rw [Eq0Add, Mul0.eq.Zero, Eq0Add]
    intro a ih
    rw [Eq_Add, Mul.eq.AddMul, ih, Mul.eq.AddMul]
    ac_rfl


-- created on 2026-10-22
-- updated on 2026-11-29
