module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_3_1.Part5
public import Lemma.Set.Eq.of.Object
open Chapter3.SetTheory Chapter3.SetTheory.Set Set
public section


/--
[Chapter3.SetTheory.Set.coe_eq_iff](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {X Y:Chapter3.Set} :
-- imply
  (X: Object) = (Y: Object) ↔  X = Y :=
-- proof
  ⟨ Eq.of.Object, by rintro rfl; rfl ⟩


-- created on 2026-10-22
-- updated on 2026-11-30
