import Def.Data.List.List.Basic
import Lemma.List.Rotate.eq.AppendDrop__Take.of.GeLength
import Lemma.List.EqDropAppend.EqLength
import Lemma.List.LengthDrop.eq.SubLength
open List


@[path, comm]
private lemma main
  {s : List α}
-- given
  (h : s.length ≥ n) :
-- imply
  (s.rotate n).drop (s.length - n) = s.take n := by
-- proof
  rw [Rotate.eq.AppendDrop__Take.of.GeLength h]
  rw [EqDropAppend.EqLength]
  apply LengthDrop.eq.SubLength


-- created on 2025-10-20
