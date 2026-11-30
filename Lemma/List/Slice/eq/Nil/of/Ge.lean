module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.List.List.Basic
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : start ≥ stop) :
-- imply
  s.slice start stop = .nil := by
-- proof
  unfold List.slice List.array_slice
  simp_all


-- created on 2025-06-07
-- updated on 2026-11-29
