module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_2_1
public import Abbrev.Analysis.Section_2_1_api
public import Def.Analysis.Section_2_2
public import Instance.LE.Nat
public import Instance.LT.Nat
public import Instance.DecidableRel.Le
public import Lemma.Nat.EqAddAdd
public import Lemma.Nat.IsPosAdd.of.IsPos
open Chapter2.Nat Nat
public section


/--
[Nat.add_pos_right](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {a b : Chapter2.Nat}
-- given
  (ha: a.IsPos) :
-- imply
  (b + a).IsPos := by
-- proof
    rw [EqAddAdd]
    exact IsPosAdd.of.IsPos ha


-- created on 2026-10-22
-- updated on 2026-11-30
