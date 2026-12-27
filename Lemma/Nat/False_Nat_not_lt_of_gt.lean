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
public import Lemma.Nat.Eq.of.Add
public import Lemma.Nat.Eq_0.Eq_0.of.EqAdd_0
public import Lemma.Nat.Eq_Add0
public import Lemma.Nat.GtIffLt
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
[Nat.not_lt_of_gt](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {a b : Chapter2.Nat} :
-- imply
  a < b ∧ a > b → False := by
-- proof
  intro h
  have hlt := h.1
  have hgt := (GtIffLt).mp h.2
  obtain ⟨k, hk⟩ := hlt.1
  obtain ⟨m, hm⟩ := hgt.1
  have hsum : k + m = 0 := by
    have : a + (k + m) = a := by
      rw [assoc, ← hk, ← hm]
    apply Eq.of.Add (a := a) (b := k + m) (c := 0)
    rw [this, Eq_Add0]
  have hk0 : k = 0 := (Eq_0.Eq_0.of.EqAdd_0 hsum).1
  apply hlt.2
  rw [hk, hk0, Eq_Add0]


-- created on 2026-10-22
-- updated on 2026-11-30
