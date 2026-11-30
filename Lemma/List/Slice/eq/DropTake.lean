module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.DropTake.eq.TakeDrop
public import Def.Data.List.List.Basic
open List
public section


@[path]
private lemma main
-- given
  (s : List α) :
-- imply
  s.slice i j = (s.take j).drop i := by
-- proof
  unfold List.slice List.array_slice
  simp
  rw [← DropTake.eq.TakeDrop]


-- created on 2025-11-28
-- updated on 2026-11-29
