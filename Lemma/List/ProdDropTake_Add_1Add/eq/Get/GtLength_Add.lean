import Lemma.List.DropTake_Add_1Add.eq.Get.GtLength_Add
open List


@[path]
private lemma main
  [MulOneClass α]
  {s : List α}
  {i : Fin s.length}
  {d : ℕ}
-- given
  (h : s.length > i + d) :
-- imply
  (((s.permute i d).take (i + d + 1)).drop (i + d)).prod = s[i] := by
-- proof
  simp [DropTake_Add_1Add.eq.Get.GtLength_Add h]


-- created on 2025-10-24
