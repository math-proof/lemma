module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
  {s : List α}
  {i : ℕ}
-- given
  (h : s.length > i)
  (a : α) :
-- imply
  s.set i a = s.take i ++ a :: s.drop (i + 1) := by
-- proof
  apply List.set_eq_take_cons_drop a h


-- created on 2025-07-05
-- updated on 2026-11-29
