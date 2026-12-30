import Lemma.List.EqDrop.LeLength
import Lemma.List.Tail.eq.Drop_1
open List


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length ≤ 1) :
-- imply
  s.tail = [] := by
-- proof
  rw [Tail.eq.Drop_1]
  rw [EqDrop.LeLength]
  omega


-- created on 2025-11-04
