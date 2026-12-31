import Lemma.List.Set_Add_1.eq.ConsGet_0SetTail.GtLength_0
open List


@[path]
private lemma main
  {s : List α}
-- given
  (h_s : s.length > 0)
  (h_i : i > 0)
  (a : α) :
-- imply
  s.set i a = s[0] :: s.tail.set (i - 1) a := by
-- proof
  rw [← Set_Add_1.eq.ConsGet_0SetTail.GtLength_0 h_s]
  grind


-- created on 2026-07-10
