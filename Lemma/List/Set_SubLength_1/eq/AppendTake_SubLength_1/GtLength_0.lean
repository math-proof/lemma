import Lemma.List.Set.eq.Append_Cons_Drop_Add_1.GtLength
open List


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length > 0)
  (a : α) :
-- imply
  s.set (s.length - 1) a = s.take (s.length - 1) ++ [a] := by
-- proof
  rw [Set.eq.Append_Cons_Drop_Add_1.GtLength]
  .
    grind
  .
    simpa


-- created on 2026-07-04
-- updated on 2026-12-31
