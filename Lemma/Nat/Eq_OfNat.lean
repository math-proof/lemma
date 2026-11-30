module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_3_1.Part5
public import Lemma.Nat.EqNat
open Chapter3.SetTheory.Set Chapter3.SetTheory Nat
public section


/--
[Chapter3.SetTheory.Set.nat_equiv_coe_of_coe''](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {n:ℕ} :
-- imply
  ((OfNat.ofNat n:Chapter3.Nat):ℕ) = n :=
-- proof
  EqNat


-- created on 2026-10-22
-- updated on 2026-11-30
