module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_3_1.Part5
open Chapter3.SetTheory.Set Chapter3.SetTheory
public section


/--
[Chapter3.SetTheory.Set.specification_axiom](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {A:Chapter3.Set}
  {P: A → Prop}
  {x:Object}
-- given
  (h: x ∈ A.specify P) :
-- imply
  x ∈ A :=
-- proof
  (Chapter3.SetTheory.specification_axiom A P).1 x h


-- created on 2026-10-22
-- updated on 2026-11-30
