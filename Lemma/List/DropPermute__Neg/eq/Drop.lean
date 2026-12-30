import Lemma.List.EqDropAppend.EqLength
import Lemma.List.Permute__Neg.eq.Append_AppendRotateDropTake
import Lemma.Nat.EqMin.of.Lt
import Def.Data.List.List.Basic
open List Nat


@[path, comm]
private lemma main
  {s : List α}
-- given
  (i : Fin s.length)
  (d : ℕ) :
-- imply
  (s.permute i (-d)).drop (i + 1) = s.drop (i + 1) := by
-- proof
  rw [Permute__Neg.eq.Append_AppendRotateDropTake.simp]
  rw [EqDropAppend.EqLength]
  simp
  grind


-- created on 2025-10-27
