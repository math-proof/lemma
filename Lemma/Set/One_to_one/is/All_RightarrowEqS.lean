module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
public section


/--
[Function.one_to_one_iff](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {X Y : Chapter3.Set}
  {f : Chapter3.Function X Y} :
-- imply
  f.one_to_one ↔ ∀ x x' : X, f x = f x' → x = x' := by
-- proof
  constructor
  ·
    intro h x x' hfeq
    contrapose! hfeq
    exact h x x' hfeq
  ·
    intro h x x' hne
    contrapose! hne
    exact h x x' hne


-- created on 2026-10-22
-- updated on 2026-11-29
