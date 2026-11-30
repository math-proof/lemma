module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_3_1.Part5
open Chapter3.SetTheory.Set Chapter3.SetTheory
public section


/--
[Chapter3.SetTheory.Set.mem_singleton](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {x a:Object} :
-- imply
  x ∈ ({a}:Chapter3.Set) ↔ x = a :=
-- proof
  singleton_axiom x a


-- created on 2026-10-22
-- updated on 2026-11-30
