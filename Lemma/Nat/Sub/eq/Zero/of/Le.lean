module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (h : a ≤ b) :
-- imply
  a - b = 0 := by
-- proof
  apply Nat.sub_eq_zero_of_le h


-- created on 2025-05-04
-- updated on 2026-11-29
