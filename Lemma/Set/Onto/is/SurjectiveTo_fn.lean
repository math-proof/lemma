module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
public section


/--
[Function.onto_iff](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {X Y : Chapter3.Set}
  {f : Chapter3.Function X Y} :
-- imply
  f.onto ↔ Function.Surjective f.to_fn := by
-- proof
  rfl


-- created on 2026-10-22
-- updated on 2026-11-29
