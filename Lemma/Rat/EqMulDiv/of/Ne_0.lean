module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [GroupWithZero α]
  {b : α}
-- given
  (h : b ≠ 0)
  (a : α) :
-- imply
  a / b * b = a := by
-- proof
  apply div_mul_cancel₀ a h


-- created on 2025-03-30
-- updated on 2026-11-29
