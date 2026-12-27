module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_2_1
public import Abbrev.Analysis.Section_2_1_api
public import Def.Analysis.Section_2_2
public import Instance.LE.Nat
public import Instance.LT.Nat
public import Instance.DecidableRel.Le
public import Lemma.Nat.Eq_Add
public import Lemma.Nat.Eq0Add
open Chapter2.Nat Nat
public section


/--
[Nat.one_add](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {m:Chapter2.Nat} :
-- imply
  1 + m = m++ := by
-- proof
    rw [show 1 = 0++ from rfl, Eq_Add, Eq0Add]


-- created on 2026-10-22
-- updated on 2026-11-30
