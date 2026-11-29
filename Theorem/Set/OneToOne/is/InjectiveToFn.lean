module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
public import Lemma.Set.One_to_one.is.All_RightarrowEqS
open Chapter3 hiding Nat Set
open Chapter3.Function
open Set


public section

/--
[Function.one_to_one_iff'](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private theorem main
  [SetTheory]
  {X Y: Chapter3.Set}
  {f: Function X Y} :
-- imply
  f.one_to_one ↔ Function.Injective f.to_fn :=
-- proof
  by
    rw [One_to_one.is.All_RightarrowEqS, Function.Injective]


-- created on 2026-10-22
-- updated on 2026-10-26
