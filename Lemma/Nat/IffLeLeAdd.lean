module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_2_1
public import Abbrev.Analysis.Section_2_1_api
public import Def.Analysis.Section_2_2
public import Instance.LE.Nat
public import Instance.LT.Nat
public import Instance.DecidableRel.Le
public import Lemma.Nat.Ge.is.Add.ge.Add
public import Lemma.Nat.GeIffLe
open Chapter2.Nat Nat
public section


/--
[Nat.add_le_add_left](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {a b c : Chapter2.Nat} :
-- imply
  a ≤ b ↔ c + a ≤ c + b := by
-- proof
  rw [← GeIffLe, ← GeIffLe]
  exact Ge.is.Add.ge.Add (a := b) (b := a)


-- created on 2026-10-22
-- updated on 2026-11-30
