module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.Drop.eq.Nil.of.LeLength
public import Lemma.List.DropAppend.eq.AppendDropS
open List
public section


@[path]
private lemma main
-- given
  (h : a.length ≤ i)
  (b : List α) :
-- imply
  (a ++ b).drop i = b.drop (i - a.length) := by
-- proof
  rw [DropAppend.eq.AppendDropS]
  rw [Drop.eq.Nil.of.LeLength h]
  simp


-- created on 2025-10-03
-- updated on 2026-11-29
