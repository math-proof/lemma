module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_3_1.Part5
open Chapter3.SetTheory.Set Chapter3.SetTheory
public section


/--
[Chapter3.SetTheory.Set.nat_equiv_coe_of_coe'](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {n:Chapter3.Nat} :
-- imply
  ((n:ℕ):Chapter3.Nat) = n :=
-- proof
  Equiv.symm_apply_apply Chapter3.SetTheory.Set.nat_equiv.symm n


-- created on 2026-10-22
-- updated on 2026-11-30
