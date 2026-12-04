import Lemma.List.ProdTakeDrop.eq.MulProdTakeDrop.of.GtLength_Add
open List Nat


/--
attribute generated:
- [path](?lemma=List.ProdTakeDrop.eq.Mul_ProdTakeDrop.of.GtLength_Add)
- [comm](?lemma=List.Mul_ProdTakeDrop.eq.ProdTakeDrop.of.GtLength_Add)
-/
@[path, comm]
private lemma main
  [CommMonoid α]
  {s : List α}
-- given
  (h : i + d < s.length) :
-- imply
  ((s.drop i).take (d + 1)).prod = s[i + d] * ((s.drop i).take d).prod := by
-- proof
  simp [ProdTakeDrop.eq.MulProdTakeDrop.of.GtLength_Add h, mul_comm]


-- created on 2025-10-29
-- updated on 2026-12-04
