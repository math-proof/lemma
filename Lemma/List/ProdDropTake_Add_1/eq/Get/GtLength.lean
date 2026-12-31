import Lemma.List.DropTake_Add_1.eq.Get.GtLength
open List


@[path]
private lemma main
  [MulOneClass α]
  {s : List α}
-- given
  (h : s.length > i) :
-- imply
  ((s.take (i + 1)).drop i).prod = s[i] := by
-- proof
  simp [DropTake_Add_1.eq.Get.GtLength h]


-- created on 2025-10-27
