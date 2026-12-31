module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length < i)
  (x : α) :
-- imply
  s.insertIdx i x = s := by
-- proof
  apply List.insertIdx_of_length_lt h


-- created on 2025-10-03
-- updated on 2026-11-29
