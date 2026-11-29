module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma Comm
  [LinearOrder α]
  {a b : α} :
-- imply
  a ⊓ b = b ⊓ a := by
-- proof
  apply min_comm


-- created on 2025-06-06
-- updated on 2026-11-29
