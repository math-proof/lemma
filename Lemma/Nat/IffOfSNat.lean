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
public import Lemma.Nat.Nat.is.Eq
public import Lemma.Nat.OfNat.eq.Object
public import Lemma.Nat.Nat.eq.Object
public import Lemma.Set.Val.is.Eq
open Chapter3.SetTheory.Set Chapter3.SetTheory Nat Set
public section


/--
[Chapter3.SetTheory.Set.ofNat_inj'](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {n m:ℕ} :
-- imply
  (OfNat.ofNat n : Object) = (OfNat.ofNat m : Object) ↔ OfNat.ofNat n = OfNat.ofNat m := by
-- proof
    simp only [←Nat.eq.Object, OfNat.eq.Object, Val.is.Eq, Nat.is.Eq]
    rfl


-- created on 2026-10-22
-- updated on 2026-11-30
