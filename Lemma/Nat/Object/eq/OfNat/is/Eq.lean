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
public import Lemma.Nat.IffOfSNat
open Chapter3.SetTheory.Set Chapter3.SetTheory Nat
public section


/--
[Chapter3.SetTheory.Set.nat_coe_eq_iff](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {m n : ℕ} :
-- imply
  (m:Object) = OfNat.ofNat n ↔ m = n :=
-- proof
  IffOfSNat (n := m) (m := n)


-- created on 2026-10-22
-- updated on 2026-11-30
