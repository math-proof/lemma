module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2_api
public import Abbrev.Analysis.Section_2_3.Part2
public import Instance.HomogeneousPow.Nat
public import Lemma.Nat.AppendPow.eq.MulPow
public import Lemma.Nat.EqPow_01
public import Lemma.Nat.Eq1Mul
open Chapter2.Nat Nat
public section


/--
[Nat.pow_one](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_3.lean)
-/
@[path]
private lemma main
  {m: Chapter2.Nat} :
-- imply
  m ^ (1:Chapter2.Nat) = m := by
-- proof
    rw [← zero_succ, AppendPow.eq.MulPow, EqPow_01, Eq1Mul]


-- created on 2026-10-22
-- updated on 2026-11-30
