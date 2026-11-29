import Lemma.List.DropTakePermute.eq.RotateTakeDrop
import Lemma.List.EqTake.of.LeLength
open List


@[path, comm]
private lemma main
  {s : List α}
  {i : Fin s.length}
  {d : ℕ}
-- given
  (h : i + d ≥ s.length - 1) :
-- imply
  (s.permute i d).drop i = ((s.drop i).take (d + 1)).rotate 1 := by
-- proof
  rw [RotateTakeDrop.eq.DropTakePermute]
  rw [EqTake.of.LeLength (by simp; omega)]


-- created on 2025-10-27
