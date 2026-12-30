import Lemma.List.EqAppendTake_SubLength_1Get.GtLength_0
open List


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length = n + 1) :
-- imply
  s.take n ++ [s[n]] = s := by
-- proof
  have := EqAppendTake_SubLength_1Get.GtLength_0 (s := s) (by omega)
  simp_all


-- created on 2025-10-28
