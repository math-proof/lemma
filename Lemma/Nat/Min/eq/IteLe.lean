module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [LinearOrder α]
-- given
  (a b : α) :
-- imply
  a ⊓ b = if a ≤ b then
    a
  else
    b := by
-- proof
  apply min_def


-- created on 2018-08-07
-- updated on 2026-11-29
