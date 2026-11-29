import Initialize.Tactic.Attr.Basic
import Lemma.List.Drop.eq.Cons_Drop_Add_1.of.GtLength
open List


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
