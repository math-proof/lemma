module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
public import Lemma.Set.Eq.is.P
open Set
public section


/--
[Function.eval_of](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {X Y : Chapter3.Set}
  {f : X → Y}
  {x : X} :
-- imply
  (Chapter3.Function.mk_fn f) x = f x := by
-- proof
  symm
  rw [Eq.is.P]


-- created on 2026-10-22
-- updated on 2026-11-29
