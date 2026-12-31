import Lemma.List.DropPermute.eq.Append_Drop_AddAdd.GtLength_Add
open List


@[path, comm]
private lemma main
  {s : List α}
-- given
  (h_i : s.length > i)
  (h_d : i ≥ d) :
-- imply
  (s.permute ⟨i, h_i⟩ (-d)).drop (i - d + 1) = (s.take i).drop (i - d) ++ s.drop (i + 1) := by
-- proof
  have := DropPermute.eq.Append_Drop_AddAdd.GtLength_Add (s := s) (i := i - d) (d := d) (by omega)
  simp_all [TakeDrop.eq.DropTake]


-- created on 2025-11-16
