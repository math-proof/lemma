module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {a b : ℕ}
-- given
  (h : a ≥ b) :
-- imply
  a - (a - b) = b := by
-- proof
  apply Nat.sub_sub_self h


-- created on 2025-06-17
-- updated on 2026-11-29
