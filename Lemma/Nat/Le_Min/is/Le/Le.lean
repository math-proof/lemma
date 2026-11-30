module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
  [LinearOrder α]
-- given
  (x a b : α) :
-- imply
  x ≤ a ⊓ b ↔ x ≤ a ∧ x ≤ b := by
-- proof
  constructor <;>
  · 
    intros
    simp_all


-- created on 2025-09-29
-- updated on 2026-11-29
