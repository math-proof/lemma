module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2_api
public import Abbrev.Analysis.Section_2_3.Part2
public import Instance.HomogeneousPow.Nat
public import Lemma.Nat.All.of.All_Nat_induction
public import Lemma.Nat.Mul.eq.AddMul
public import Lemma.Nat.EqMul__0
public import Lemma.Nat.AddEqAdd
public import Lemma.Nat.Eq_Add0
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
    · rw [EqMul__0]
    intro m ih
    rw [Mul.eq.AddMul, ih]
    have hone : (1 : Chapter2.Nat) = 0++ := rfl
    rw [hone, AddEqAdd, Eq_Add0]


-- created on 2026-10-22
-- updated on 2026-11-29
