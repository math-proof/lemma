module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_3_1_order
open Chapter3.SetTheory.Set Chapter3.SetTheory
public section


/--
[Chapter3.SetTheory.Set.disjoint_iff](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {A B:Chapter3.Set} :
-- imply
  Disjoint A B ↔ A ∩ B = ∅ := by
-- proof
    convert _root_.disjoint_iff


-- created on 2026-10-22
-- updated on 2026-11-30
