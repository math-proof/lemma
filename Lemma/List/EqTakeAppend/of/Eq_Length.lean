module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.EqTakeAppend
open List
public section


@[path]
private lemma main
  {a : List α}
-- given
  (h : a.length = n)
  (b : List α) :
-- imply
  (a ++ b).take n = a := by
-- proof
  rw [← h]
  apply EqTakeAppend


-- created on 2025-05-17
-- updated on 2026-11-29
