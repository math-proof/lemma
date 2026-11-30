module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_3_1.Part5
public import Lemma.Set.All_Empty
public import Lemma.Set.Eq.of.All_In
open Chapter3.SetTheory.Set Chapter3.SetTheory Set
public section


/--
[Chapter3.SetTheory.Set.nonempty_def](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {X:Chapter3.Set}
-- given
  (h: X ≠ ∅) :
-- imply
  ∃ x, x ∈ X := by
-- proof
    -- This proof is written to follow the structure of the original text.
    by_contra! this
    have claim (x:Object) : x ∈ X ↔ x ∈ (∅:Set) := by simp [this, All_Empty]
    apply Eq.of.All_In at claim
    contradiction


-- created on 2018-09-06
-- updated on 2026-11-30
