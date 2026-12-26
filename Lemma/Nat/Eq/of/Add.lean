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
public import Lemma.Nat.Eq_Add
open Chapter2.Nat Nat
public section


/--
[Nat.add_left_cancel](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {a b c:Chapter2.Nat}
-- given
  (habc: a + b = a + c) :
-- imply
  b = c := by
-- proof
    suffices ∀ a, a + b = a + c → b = c from this a habc
    apply All.of.All_Nat_induction
    ·
      intro hbc
      rwa [Eq0Add, Eq0Add] at hbc
    intro a ih hbc
    rw [Eq_Add, Eq_Add] at hbc
    exact ih (succ_cancel hbc)


-- created on 2026-10-22
-- updated on 2026-11-30
