module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length > i) :
-- imply
  (s.eraseIdx i).length = s.length - 1 := by
-- proof
  apply List.length_eraseIdx_of_lt h


-- created on 2025-06-09
-- updated on 2026-11-29
