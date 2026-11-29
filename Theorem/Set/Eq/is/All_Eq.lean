module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
public import Lemma.Set.Eq.is.P

public section

open Chapter3 hiding Nat Set
open Chapter3.Function
open Set


/--
[Function.eq_iff](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private theorem main
  [SetTheory]
  {X Y: Chapter3.Set}
  {f g: Function X Y} :
-- imply
  f = g ↔ ∀ x: X, f x = g x :=
-- proof
  by
    constructor <;> intro h
    ·
      simp [h]
    ext x y; constructor <;> intros
    ·
      rwa [←Eq.is.P, ←h x, Eq.is.P]
    rwa [←Eq.is.P, h x, Eq.is.P]


-- created on 2026-10-22
-- updated on 2026-10-26
