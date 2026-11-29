module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.List.List.Basic
public section


@[path]
private lemma main
-- given
  (s : List α) :
-- imply
  s.enumerate.length = s.length := by
-- proof
  simp [List.enumerate]


-- created on 2025-06-02
-- updated on 2026-11-29
