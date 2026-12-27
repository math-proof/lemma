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
[Nat.isPos_iff](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {n:Chapter2.Nat} :
-- imply
  n.IsPos ↔ n ≠ 0 :=
-- proof
  by rfl


-- created on 2026-10-22
-- updated on 2026-11-30
