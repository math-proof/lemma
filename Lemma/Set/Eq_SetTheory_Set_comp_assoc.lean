module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
public import Lemma.Set.Eq.is.All_Eq
public import Lemma.Set.Eq
open Chapter3.SetTheory Chapter3.SetTheory.Set Set
public section


/--
[SetTheory.Set.comp_assoc](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {W X Y Z: Chapter3.Set}
  {g: Chapter3.Function X Y}
  {f: Chapter3.Function W X}
-- given
  (h: Chapter3.Function Y Z) :
-- imply
  h ○ (g ○ f) = (h ○ g) ○ f := by
-- proof
    rw [Eq.is.All_Eq]
    intro x
    rw [_root_.Set.Eq, _root_.Set.Eq, _root_.Set.Eq, _root_.Set.Eq]


-- created on 2026-10-22
-- updated on 2026-11-30
