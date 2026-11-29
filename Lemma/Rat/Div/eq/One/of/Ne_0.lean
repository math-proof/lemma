module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [GroupWithZero α]
  {a : α}
-- given
  (h : a ≠ 0) :
-- imply
  a / a = 1 := by
-- proof
  simp [h]


-- created on 2024-07-01
-- updated on 2026-11-29
