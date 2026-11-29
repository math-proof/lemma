module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3_fn
public import Lemma.Nat.EqF333c_CoeNonzeroAdd_1
open Chapter3.SetTheory.Set Nat
public section


/--
[SetTheory.Set.f_3_3_3c_eval''](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory] :
-- imply
  f_3_3_3c (coe_nonzero 4 (by positivity)) = 3 := by
-- proof
  convert EqF333c_CoeNonzeroAdd_1 (n := 3)


-- created on 2026-10-22
-- updated on 2026-11-29
