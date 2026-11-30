module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
open Chapter3.SetTheory Chapter3.SetTheory.Set
public section


/--
[Chapter3.SetTheory.Set.P_3_3_5_existsUnique](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {x: Chapter3.Nat} :
-- imply
  ∃! y: Chapter3.Nat, P_3_3_5 x y := by
-- proof
    apply ExistsUnique.intro 7 <;> simp [P_3_3_5]


-- created on 2026-10-22
-- updated on 2026-11-30
