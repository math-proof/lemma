import Lemma.List.Append_DropTake.eq.Take.Ge
open List


@[path, comm]
private lemma main
-- given
  (s : List α)
  (i d : ℕ) :
-- imply
  s.take (i - d) ++ (s.take i).drop (i - d) = s.take i := by
-- proof
  rw [Append_DropTake.eq.Take.Ge]
  simp


-- created on 2025-10-31
