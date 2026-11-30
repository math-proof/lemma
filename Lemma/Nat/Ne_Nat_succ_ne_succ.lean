module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Abbrev.Analysis.Section_2_1
public import Lemma.Nat.Eq.of.Eq_Nat_succ_cancel
open Chapter2 hiding Nat
open Chapter2.Nat
open Nat
public section


@[path]
private lemma main
  {n m:Chapter2.Nat} :
-- imply
  n ≠ m → n++ ≠ m++ := by
-- proof
    intro h
    contrapose! h
    exact Eq.of.Eq_Nat_succ_cancel h


-- created on 2026-10-22
-- updated on 2026-11-29
