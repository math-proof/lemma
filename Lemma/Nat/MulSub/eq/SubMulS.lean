module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
-- given
  (x a b : ℕ) :
-- imply
  (a - b) * x = a * x - b * x := by
-- proof
  apply Nat.sub_mul


-- created on 2025-10-16
-- updated on 2026-11-29
