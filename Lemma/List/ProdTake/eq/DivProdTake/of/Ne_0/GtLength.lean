import Lemma.List.ProdTake_Add_1.eq.Mul_ProdTake.GtLength
import Lemma.Nat.EqDivMul.of.Ne_0
open List Nat


@[path, comm]
private lemma main
  [CommMonoidWithZero α]
  [Div α]
  [MulDivCancelClass α]
  {s : List α}
-- given
  (h : s.length > i)
  (h_i : s[i] ≠ 0) :
-- imply
  (s.take i).prod = (s.take (i + 1)).prod / s[i] := by
-- proof
  rw [ProdTake_Add_1.eq.Mul_ProdTake.GtLength h]
  rw [EqDivMul.of.Ne_0.left]
  grind


-- created on 2025-11-24
