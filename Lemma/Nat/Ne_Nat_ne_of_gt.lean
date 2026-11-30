module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2.Part2
open Chapter2.Nat
public section


/--
[Nat.ne_of_gt](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {a b:Chapter2.Nat} :
-- imply
  a > b → a ≠ b := by
-- proof
  intro h
  exact h.2.symm


-- created on 2026-10-22
-- updated on 2026-11-30
