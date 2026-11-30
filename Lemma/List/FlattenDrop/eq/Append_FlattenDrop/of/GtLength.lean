module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.Drop.eq.Cons_Drop_Add_1.of.GtLength
open List
public section


@[path]
private lemma main
  {i : ℕ}
  {s : List (List α)}
-- given
  (h : s.length > i) :
-- imply
  (s.drop i).flatten = s[i] ++ (s.drop (i + 1)).flatten := by
-- proof
  rw [Drop.eq.Cons_Drop_Add_1.of.GtLength h]
  simp [List.flatten]


-- created on 2025-06-14
-- updated on 2026-11-29
