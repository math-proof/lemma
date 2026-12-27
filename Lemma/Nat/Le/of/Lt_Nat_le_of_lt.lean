module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_2_1
public import Abbrev.Analysis.Section_2_1_api
public import Def.Analysis.Section_2_2
public import Instance.LE.Nat
public import Instance.LT.Nat
public import Instance.DecidableRel.Le
open Chapter2.Nat
public section


/--
[Nat.le_of_lt](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {n m:Chapter2.Nat}
-- given
  (hnm: n < m) :
-- imply
  n ≤ m :=
-- proof
  hnm.1


-- created on 2026-10-22
-- updated on 2026-11-30
