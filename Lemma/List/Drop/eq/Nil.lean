module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.List.List.Basic
public section


@[path]
private lemma main
-- given
  (s : List α) :
-- imply
  s.drop s.length = .nil := by
-- proof
  simp_all


-- created on 2025-06-07
-- updated on 2026-11-29
