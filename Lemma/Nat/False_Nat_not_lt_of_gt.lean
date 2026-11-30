module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2.Part2
public import Lemma.Nat.Le.of.Lt_Nat_le_of_lt
public import Lemma.Nat.Ne_Nat_ne_of_lt
open Chapter2.Nat Nat
public section


/--
[Nat.not_lt_of_gt](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {a b:Chapter2.Nat} :
-- imply
  a < b ∧ a > b → False := by
-- proof
    intro h
    have := (ge_antisymm (Le.of.Lt_Nat_le_of_lt h.1) (Le.of.Lt_Nat_le_of_lt h.2)).symm
    have := Ne_Nat_ne_of_lt h.1
    contradiction


-- created on 2026-10-22
-- updated on 2026-11-30
