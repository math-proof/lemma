module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
  [DivisionRing α]
  [CharZero α]
-- given
  (a b : ℚ) :
-- imply
  ↑(a + b) = (a + b : α) := by
-- proof
  apply Rat.cast_add a b


-- created on 2025-03-25
-- updated on 2026-11-29
