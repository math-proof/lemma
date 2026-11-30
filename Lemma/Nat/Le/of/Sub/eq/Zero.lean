module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
  {x y : ℕ}
-- given
  (h : x - y = 0) :
-- imply
  x ≤ y :=
-- proof
  Nat.le_of_sub_eq_zero h


-- created on 2025-04-11
-- updated on 2026-11-30
