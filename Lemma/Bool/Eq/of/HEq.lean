module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {a : α}
  {b : β}
-- given
  (h : HEq a b) :
-- imply
  α = β := by
-- proof
  apply type_eq_of_heq h


-- created on 2025-07-15
-- updated on 2026-11-29
