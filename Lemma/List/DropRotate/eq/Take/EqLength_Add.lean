import Lemma.List.Drop_SubLength.eq.Take.GeLength
import Lemma.Nat.Le.of.EqAdd
open List Nat


@[path, comm]
private lemma main
  {s : List α}
-- given
  (h : s.length = n + m) :
-- imply
  (s.rotate n).drop m = s.take n := by
-- proof
  have := Ge.of.Eq_Add h
  convert Drop_SubLength.eq.Take.GeLength this
  simp [h]


-- created on 2025-10-22
