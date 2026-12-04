import Lemma.List.Prod.eq.Mul_ProdEraseIdx.of.GtLength
open List Nat


@[path]
private lemma main
  [CommMonoid α]
  {s : List α}
-- given
  (h : s.length > i) :
-- imply
  s.prod = (s.eraseIdx i).prod * s[i] := by
-- proof
  rw [Prod.eq.Mul_ProdEraseIdx.of.GtLength h]
  rw [mul_comm]


-- created on 2025-11-29
-- updated on 2026-12-04
