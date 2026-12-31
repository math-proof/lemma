import Lemma.List.DropTake_Add_1Add.eq.Get.GtLength_Add
open List


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length > d) :
-- imply
  ((s.permute ⟨0, by linarith⟩ d).take (d + 1)).drop d = [s[0]] := by
-- proof
  have h := DropTake_Add_1Add.eq.Get.GtLength_Add (s := s) (i := ⟨0, by omega⟩) (d := d) (by grind)
  simp at h
  assumption


-- created on 2025-10-22
-- updated on 2026-12-31
