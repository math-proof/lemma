module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_2_1
public import Abbrev.Analysis.Section_2_1_api
public import Def.Analysis.Section_2_2
public import Instance.LE.Nat
public import Instance.LT.Nat
public import Instance.DecidableRel.Le
public import Lemma.Nat.Le.is.Any_Eq_Add
public import Lemma.Nat.Lt.is.Any_Eq_AddAndNe
public import Lemma.Nat.Eq_Add0
open Chapter2.Nat Nat
public section


/--
[Nat.le_iff_lt_or_eq](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {n m:Chapter2.Nat} :
-- imply
  n ≤ m ↔ n < m ∨ n = m := by
-- proof
    rw [Le.is.Any_Eq_Add, Lt.is.Any_Eq_AddAndNe]
    if h : n = m then
      simp [h]
      use 0
      rw [Eq_Add0]
    else
      simp [h]


-- created on 2026-10-22
-- updated on 2026-11-30
