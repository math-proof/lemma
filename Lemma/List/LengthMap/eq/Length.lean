module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (s : List α)
  (f : α → β) :
-- imply
  (s.map f).length = s.length := by
-- proof
  apply List.length_map


-- created on 2025-06-11
-- updated on 2026-11-29
