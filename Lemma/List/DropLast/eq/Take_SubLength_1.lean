module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
-- given
  (s : List α) :
-- imply
  s.dropLast = s.take (s.length - 1) := by
-- proof
  apply List.dropLast_eq_take


-- created on 2025-11-24
-- updated on 2026-11-29
