module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_3_1.Part5

public section

open Chapter3.SetTheory.Set
open Chapter3 hiding Nat Set
open Chapter3.SetTheory


/--
[SetTheory.Set.nonempty_of_inhabited](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private theorem main
  [SetTheory]
  {X:Chapter3.Set}
  {x:Object}
-- given
  (h:x ∈ X) :
-- imply
  X ≠ ∅ :=
-- proof
  by
    intro hX
    rw [hX] at h
    exact emptyset_mem x h


-- created on 2026-10-22
-- updated on 2026-11-29
