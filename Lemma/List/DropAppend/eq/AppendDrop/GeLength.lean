module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
-- given
  (h : a.length ≥ i)
  (b : List α) :
-- imply
  (a ++ b).drop i = a.drop i ++ b := by
-- proof
  apply List.drop_append_of_le_length h


-- created on 2025-06-20
-- updated on 2026-11-29
