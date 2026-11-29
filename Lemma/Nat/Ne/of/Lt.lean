module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [Preorder α]
  {x y : α}
-- given
  (h : x < y) :
-- imply
  x ≠ y := by
-- proof
  apply _root_.ne_of_lt h


-- created on 2021-01-12
-- updated on 2026-11-29
