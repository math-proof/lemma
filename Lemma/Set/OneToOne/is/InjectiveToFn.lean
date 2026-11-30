module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
public import Lemma.Set.One_to_one.is.All_RightarrowEqS
open Set
public section


/--
[Function.one_to_one_iff'](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {X Y: Chapter3.Set}
  {f: Chapter3.Function X Y} :
-- imply
  f.one_to_one ↔ _root_.Function.Injective f.to_fn := by
-- proof
    rw [One_to_one.is.All_RightarrowEqS, Function.Injective]


-- created on 2026-10-22
-- updated on 2026-11-30
