module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [GroupWithZero α]
-- given
  (a : α) :
-- imply
  0 / a = 0 := by
-- proof
  apply zero_div


-- created on 2025-01-14
-- updated on 2026-11-29
