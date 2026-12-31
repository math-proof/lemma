import Lemma.List.ProdTake_Add_1.eq.MulProdTake.GtLength
open List


@[path, comm]
private lemma main
  [CommMonoid α]
  {s : List α}
-- given
  (h : s.length > i) :
-- imply
  (s.take (i + 1)).prod = s[i] * (s.take i).prod := by
-- proof
  rw [ProdTake_Add_1.eq.MulProdTake.GtLength h]
  grind


-- created on 2025-10-27
-- updated on 2026-12-31
