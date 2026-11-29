module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [LinearOrder α]
  {a b : α}
-- given
  (h : a > b) :
-- imply
  a ⊓ b = b := by
-- proof
  apply min_eq_right
  apply le_of_lt h


-- created on 2018-09-09
-- updated on 2026-11-29
