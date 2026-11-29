module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {a b : ℕ}
-- given
  (h : a > b) :
-- imply
  a ≥ 1 := by
-- proof
  linarith [h]


-- created on 2025-06-21
-- updated on 2026-11-29
