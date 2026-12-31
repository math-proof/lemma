import Lemma.List.ProdTake_Add_1.eq.MulProdTakeDrop.Lt_Length
open List Nat


/--
attribute generated:
- [path](?lemma=List.ProdTake_Add_1.eq.Mul_ProdTakeDrop.Lt_Length)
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
  simp [ProdTake_Add_1.eq.MulProdTakeDrop.Lt_Length h, mul_comm]


-- created on 2025-10-29
-- updated on 2026-12-31
