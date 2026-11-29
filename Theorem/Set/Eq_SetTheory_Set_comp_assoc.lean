module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
public import Theorem.Set.Eq.is.All_Eq
public import Theorem.Set.Eq
open Chapter3 hiding Nat Set
open Chapter3.SetTheory
open Chapter3.SetTheory.Set
open Set


public section

/--
[SetTheory.Set.comp_assoc](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private theorem main
  [SetTheory]
  {W X Y Z: Chapter3.Set}
  {g: Function X Y}
  {f: Function W X}
-- given
  (h: Function Y Z) :
-- imply
  h ○ (g ○ f) = (h ○ g) ○ f :=
-- proof
  by
    rw [Eq.is.All_Eq]
    intro x
    rw [_root_.Set.Eq, _root_.Set.Eq, _root_.Set.Eq, _root_.Set.Eq]


-- created on 2026-10-22
-- updated on 2026-11-29
