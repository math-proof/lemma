module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
public import Lemma.Set.EqMk_fnFunction
open Chapter3 hiding Nat Set
open Chapter3.Function
open Set


public section

/--
[Function.comp_eval](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private theorem main
  [SetTheory]
  {X Y Z: Chapter3.Set}
  {g: Function Y Z}
  {f: Function X Y}
  {x: X} :
-- imply
  (g ○ f) x = g (f x) :=
-- proof
  EqMk_fnFunction


-- created on 2026-10-22
-- updated on 2026-10-26
