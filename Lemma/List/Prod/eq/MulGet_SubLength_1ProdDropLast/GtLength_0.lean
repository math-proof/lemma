import Lemma.List.Prod.eq.MulProdDropLast_Get_SubLength_1.GtLength_0
open List Nat


/--
attribute generated:
- [path](?lemma=List.Prod.eq.MulGet_SubLength_1ProdDropLast.GtLength_0)
- [comm](?lemma=List.Mul_ProdDropLast.eq.Prod.of.GtLength_0)
-/
@[path, comm]
private lemma main
  [CommMonoid α]
  {s : List α}
-- given
  (h : s.length > 0) :
-- imply
  s.prod = s[s.length - 1] * s.dropLast.prod := by
-- proof
  simpa [mul_comm] using Prod.eq.MulProdDropLast_Get_SubLength_1.GtLength_0 h


-- created on 2025-11-24
-- updated on 2026-12-31
