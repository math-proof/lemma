module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.List.List.Basic
public section


@[path]
private lemma main
-- given
  (s : List α) :
-- imply
  s.slice 0 n = s.take n := by
-- proof
  unfold List.slice List.array_slice Function.comp
  simp


-- created on 2025-06-18
-- updated on 2026-11-29
