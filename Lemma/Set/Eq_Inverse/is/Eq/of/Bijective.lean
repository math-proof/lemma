module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3_inv
public import Lemma.Set.Eq.is.P
open Set
public section


/--
[Function.inverse_eval](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {X Y : Chapter3.Set}
  {f : Chapter3.Function X Y}
  {y : Y}
  {x : X}
-- given
  (h : f.bijective) :
-- imply
  x = (f.inverse h) y ↔ f x = y :=
-- proof
  Eq.is.P


-- created on 2026-10-22
-- updated on 2026-11-29
