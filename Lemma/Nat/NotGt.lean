module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [Preorder α]
  {a : α} :
-- imply
  ¬(a > a) := by
-- proof
  apply lt_irrefl


-- created on 2025-03-27
-- updated on 2026-11-29
