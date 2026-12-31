import Lemma.List.DropAppend.eq.AppendDrop.GeLength
import Lemma.List.InsertIdx.eq.Append_InsertIdxDrop.Ge.GeLength
open List


@[path]
private lemma main
  {s : List α}
-- given
  (h_i : s.length ≥ j)
  (h_j : i ≥ j)
  (x : α) :
-- imply
  (s.insertIdx i x).drop j = (s.drop j).insertIdx (i - j) x := by
-- proof
  rw [InsertIdx.eq.Append_InsertIdxDrop.Ge.GeLength h_i h_j]
  rw [DropAppend.eq.AppendDrop.GeLength]
  ·
    simp
  ·
    simp
    omega


-- created on 2025-11-26
-- updated on 2026-11-21
