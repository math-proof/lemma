import Lemma.List.ProdSet__MulGet.eq.MulProd
open List Nat


@[path]
private lemma main
  [CommMonoid α]
  {s : List α}
-- given
  (i : Fin s.length)
  (t : α) :
-- imply
  (s.set i (t * s[i])).prod = t * s.prod := by
-- proof
  simpa [mul_comm] using ProdSet__MulGet.eq.MulProd i t


-- created on 2025-07-12
-- updated on 2026-12-04
