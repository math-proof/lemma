module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_2_1
public import Abbrev.Analysis.Section_2_1_api
public import Def.Analysis.Section_2_2
public import Instance.LE.Nat
public import Instance.LT.Nat
public import Instance.DecidableRel.Le
public import Lemma.Nat.All.of.All_Nat_induction
public import Lemma.Nat.Eq0Add
public import Lemma.Nat.Eq_Add0
public import Lemma.Nat.Eq_Add
public import Lemma.Nat.AddEqAdd
open Chapter2.Nat Nat
public section


/--
[Nat.add_comm](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {n m:Chapter2.Nat} :
-- imply
  n + m = m + n := by
-- proof
    revert n
    apply All.of.All_Nat_induction
    · rw [Eq0Add, Eq_Add0]
    intro n ih
    rw [Eq_Add]
    rw [AddEqAdd, ih]


-- created on 2026-10-22
-- updated on 2026-11-30
