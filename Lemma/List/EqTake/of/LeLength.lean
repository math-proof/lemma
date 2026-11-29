module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
  {s : List α}
-- given
  (h : s.length ≤ n) :
-- imply
  s.take n = s := by
-- proof
  apply List.take_of_length_le h


-- created on 2025-06-16
-- updated on 2026-11-29
