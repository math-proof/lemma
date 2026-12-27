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
open Chapter3.SetTheory.Set Chapter3.SetTheory
public section


/--
[Chapter3.SetTheory.Set.nat_equiv_symm_inj](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {n m:Chapter3.Nat} :
-- imply
  (n:ℕ) = (m:ℕ) ↔ n = m :=
-- proof
  Equiv.apply_eq_iff_eq Chapter3.SetTheory.Set.nat_equiv.symm


-- created on 2026-10-22
-- updated on 2026-11-30
