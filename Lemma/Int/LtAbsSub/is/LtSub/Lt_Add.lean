module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
  [AddCommGroup α]
  [LinearOrder α]
  [IsOrderedAddMonoid α]
-- given
  (x a d : α) :
-- imply
  |x - a| < d ↔ a - d < x ∧ x < a + d := by
-- proof
  rw [abs_sub_lt_iff]
  grind


-- created on 2025-12-08
-- updated on 2026-11-29
