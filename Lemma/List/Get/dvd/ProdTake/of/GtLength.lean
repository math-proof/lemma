import Lemma.List.ProdTake_Add_1.eq.MulProdTake.GtLength
open List


@[path]
private lemma main
  [CommMonoid α]
  {s : List α}
-- given
  (h : s.length > i) :
-- imply
  s[i] ∣ (s.take (i + 1)).prod := by
-- proof
  simp [ProdTake_Add_1.eq.MulProdTake.GtLength h]


-- created on 2025-11-15
