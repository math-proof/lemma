module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_2_1
public import Abbrev.Analysis.Section_2_1_api
public import Def.Analysis.Section_2_2
public import Instance.LE.Nat
public import Instance.LT.Nat
public import Instance.DecidableRel.Le
public import Lemma.Nat.AddEqAdd
public import Lemma.Nat.All.of.All_Nat_induction
public import Lemma.Nat.Eq_Add0
public import Lemma.Nat.Le.is.Any_Eq_Add
open Chapter2.Nat Nat
public section


private lemma assoc
  {a b c : Chapter2.Nat} :
-- imply
  a + (b + c) = a + b + c := by
-- proof
  revert c
  apply All.of.All_Nat_induction
  ·
    rw [Eq_Add0, Eq_Add0]
  ·
    intro c ih
    rw [AddEqAdd, AddEqAdd, ih, ← AddEqAdd]

/--
[Nat.le_trans](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {a b c : Chapter2.Nat}
-- given
  (hab : a ≤ b)
  (hbc : b ≤ c) :
-- imply
  a ≤ c := by
-- proof
  obtain ⟨k, hk⟩ := (Le.is.Any_Eq_Add).mp hab
  obtain ⟨m, hm⟩ := (Le.is.Any_Eq_Add).mp hbc
  refine (Le.is.Any_Eq_Add).mpr ⟨k + m, ?_⟩
  rw [hm, hk, ← assoc]


-- created on 2026-10-22
-- updated on 2026-11-30
