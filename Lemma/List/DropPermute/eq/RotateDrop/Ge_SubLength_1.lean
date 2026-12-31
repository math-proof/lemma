import Lemma.List.DropPermute.eq.RotateTake_Add_1.Ge_SubLength_1
open List


@[path]
private lemma main
  {s : List α}
  {i : Fin s.length}
-- given
  (h : i + d ≥ s.length - 1) :
-- imply
  (s.permute i ↑d).drop i = (s.drop i).rotate 1 := by
-- proof
  rw [DropPermute.eq.RotateTake_Add_1.Ge_SubLength_1 h]
  congr
  apply EqTake.of.LeLength
  simp
  omega


-- created on 2025-10-27
