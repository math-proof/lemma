module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2.Part2
public import Lemma.Nat.All.of.All_Nat_induction
public import Lemma.Nat.Eq_Add0
public import Lemma.Nat.AddEqAdd
open Chapter2.Nat Nat
public section


/--
[Nat.add_pos_left](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {a b : Chapter2.Nat}
-- given
  (ha: a.IsPos) :
-- imply
  (a + b).IsPos := by
-- proof
    revert b
    apply All.of.All_Nat_induction
    · rwa [Eq_Add0]
    intro b hab
    rw [AddEqAdd]
    have : (a + b)++ ≠ 0 := succ_ne _
    exact this


-- created on 2026-10-22
-- updated on 2026-11-30
