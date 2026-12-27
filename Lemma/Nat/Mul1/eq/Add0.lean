module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2_api
public import Abbrev.Analysis.Section_2_3.Part2
public import Instance.HomogeneousPow.Nat
public import Lemma.Nat.Mul.eq.AddMul
public import Lemma.Nat.EqMul__0
open Chapter2.Nat Nat
public section


/--
[Nat.one_mul'](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_3.lean)
-/
@[path]
private lemma main
  {m : Chapter2.Nat} :
-- imply
  1 * m = 0 + m := by
-- proof
  rw [← zero_succ, Mul.eq.AddMul, EqMul__0]


-- created on 2026-10-22
-- updated on 2026-11-29
