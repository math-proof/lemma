module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.All.of.All_Nat_induction
public import Lemma.Nat.EqRecurse
public import Lemma.Nat.EqRecurseNat0
public import Abbrev.Analysis.Section_2_2
public import Abbrev.Analysis.Section_2_1
public import Abbrev.Analysis.Section_2_1_api
public import Def.Analysis.Section_2_2
public import Instance.LE.Nat
public import Instance.LT.Nat
public import Instance.DecidableRel.Le
open Chapter2.Nat
public section


/--
[Nat.le_refl](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {a:Chapter2.Nat} :
-- imply
  a ≤ a := by
-- proof
  refine ⟨0, ?_⟩
  show a = Chapter2.Nat.recurse (fun _ sum ↦ sum++) 0 a
  revert a
  apply _root_.Nat.All.of.All_Nat_induction
  ·
    rw [_root_.Nat.EqRecurseNat0]
  ·
    intro n ih
    rw [_root_.Nat.EqRecurse]
    rw [← ih]


-- created on 2026-10-22
-- updated on 2026-11-30
