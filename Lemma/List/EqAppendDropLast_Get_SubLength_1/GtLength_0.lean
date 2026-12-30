import Lemma.List.Drop_SubLength_1.eq.Get_SubLength_1.GtLength_0
import Lemma.List.DropLast.eq.Take_SubLength_1
import Lemma.List.EqAppendTake__Drop
open List


@[path, comm]
private lemma main
  {s : List α}
-- given
  (h : s.length > 0) :
-- imply
  s.dropLast ++ [s[s.length - 1]] = s := by
-- proof
  have := EqAppendTake__Drop s (s.length - 1)
  rw [Drop_SubLength_1.eq.Get_SubLength_1.GtLength_0 h] at this
  rwa [DropLast.eq.Take_SubLength_1]


-- created on 2025-11-24
-- updated on 2026-12-30
