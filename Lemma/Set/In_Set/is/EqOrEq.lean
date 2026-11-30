module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_3_1.Part5
public import Lemma.Set.In_Set.is.Eq
public import Lemma.Set.In_Union.is.InOrIn
public import Lemma.Set.Set.eq.Union
open Chapter3.SetTheory.Set Chapter3.SetTheory Set
public section


/--
[Chapter3.SetTheory.Set.mem_pair](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {x a b:Object} :
-- imply
  x ∈ ({a,b}:Chapter3.Set) ↔ (x = a ∨ x = b) := by
-- proof
    simp [Set.eq.Union, In_Union.is.InOrIn, In_Set.is.Eq]


-- created on 2026-10-22
-- updated on 2026-11-30
