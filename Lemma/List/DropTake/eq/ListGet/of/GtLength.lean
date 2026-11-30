module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.Drop.eq.Cons_Drop_Add_1.of.GtLength
public import Lemma.List.TakeCons.eq.List
public import Lemma.List.DropTake.eq.TakeDrop
open List
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length > i) :
-- imply
  (s.take (i + 1)).drop i = [s[i]] := by
-- proof
  rw [DropTake.eq.TakeDrop]
  simp
  rw [Drop.eq.Cons_Drop_Add_1.of.GtLength (by assumption)]
  rw [TakeCons.eq.List]


-- created on 2025-06-14
-- updated on 2026-11-29
