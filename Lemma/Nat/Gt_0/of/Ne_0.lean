module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {n : ℕ}
-- given
  (h : n ≠ 0) :
-- imply
  n > 0 := by
-- proof
  apply Nat.pos_of_ne_zero h


-- created on 2018-03-17
-- updated on 2026-11-29
