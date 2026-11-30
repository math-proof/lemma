module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2.Part2
public import Lemma.Nat.False_Nat_not_lt_of_gt
open Chapter2.Nat Nat
public section


/--
[Nat.not_lt_self](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {a: Chapter2.Nat}
-- given
  (h : a < a) :
-- imply
  False := by
-- proof
    apply False_Nat_not_lt_of_gt (a := a) (b := a)
    simp [h]


-- created on 2026-10-22
-- updated on 2026-11-30
