module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Analysis.Section_3_1.Part2
public import Instance.NatCast.Nat
public import Instance.Coe.Nat.Nat
public import Instance.NatCast.Object
public import Instance.OfNat.Object.Type
public import Instance.Coe.Set.Set_Object
public import Instance.OfNat.Nat.Type
public import Lemma.Nat.Nat.eq.Object
public import Lemma.Nat.Nat.is.Eq
open Chapter3.SetTheory.Set Chapter3.SetTheory Chapter3.SetTheory.Object Nat
public section


/--
[Chapter3.SetTheory.Object.natCast_inj](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {n m:ℕ} :
-- imply
  (n : Object) = (m : Object) ↔ n = m := by
-- proof
    simp [←_root_.Nat.Nat.eq.Object, Subtype.val_inj, Nat.is.Eq]


-- created on 2026-10-22
-- updated on 2026-11-30
