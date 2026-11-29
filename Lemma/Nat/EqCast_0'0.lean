module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [AddMonoidWithOne R] :
-- imply
  (Nat.cast (R := R) 0) = 0 := by
-- proof
  apply Nat.cast_zero


-- created on 2025-06-08
-- updated on 2026-11-29
