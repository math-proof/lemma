import Lemma.List.ProdSet__MulGet.eq.MulProd.of.GtLength
open List Nat


/--
attribute generated:
- [path](?lemma=List.ProdSet__Mul_Get.eq.Mul_Prod.of.GtLength)
- [fin](?lemma=List.ProdSet__Mul_Get.eq.Mul_Prod.of.GtLength.fin)
-/
@[path, fin]
private lemma main
  [CommMonoid α]
  {s : List α}
-- given
  (h : s.length > i)
  (t : α) :
-- imply
  (s.set i (t * s[i])).prod = t * s.prod := by
-- proof
  simpa [mul_comm] using ProdSet__MulGet.eq.MulProd.of.GtLength h t


-- created on 2025-07-12
-- updated on 2026-12-04
