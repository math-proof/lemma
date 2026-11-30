module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2.Part2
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
