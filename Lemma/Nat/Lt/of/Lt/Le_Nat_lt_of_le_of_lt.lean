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
public import Lemma.Nat.Le.is.Any_Eq_Add
public import Lemma.Nat.Lt.is.Any_Eq_AddAndNe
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
[Nat.lt_of_le_of_lt](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {a b c : Chapter2.Nat}
-- given
  (hab : a ≤ b)
  (hbc : b < c) :
-- imply
  a < c := by
-- proof
  rw [Le.is.Any_Eq_Add] at hab
  rw [Lt.is.Any_Eq_AddAndNe] at hbc
  obtain ⟨d, hd⟩ := hab
  obtain ⟨⟨e, he⟩, hne⟩ := hbc
  refine ⟨⟨d + e, ?_⟩, ?_⟩
  ·
    rw [he, hd, ← assoc]
  ·
    intro hac
    apply hne
    have hde : d + e = 0 := by
      have : a + (d + e) = a := by
        rw [assoc, ← hd, ← he, ← hac]
      apply Eq.of.Add (a := a) (b := d + e) (c := 0)
      rw [this, Eq_Add0]
    have he0 : e = 0 := (Eq_0.Eq_0.of.EqAdd_0 hde).2
    rw [he, he0, Eq_Add0]


-- created on 2026-10-22
-- updated on 2026-11-30
