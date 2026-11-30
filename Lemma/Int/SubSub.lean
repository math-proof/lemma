module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Theorem.Int.Sub_Add.eq.SubSub
open Int
public section


@[path]
private lemma main
  [SubtractionCommMonoid α]
  {a b c : α} :
-- imply
  a - b - c = a - c - b := by
-- proof
  repeat rw [SubSub.eq.Sub_Add]
  rw [add_comm]

@[path]
private lemma Comm
  [SubtractionCommMonoid α]
  {a b c : α} :
-- imply
  a - b - c = a - c - b := by
-- proof
  exact main


-- created on 2025-06-06
-- updated on 2026-11-30
