import Lemma.List.ProdDrop.eq.Mul_ProdDrop_Add_1.of.GtLength
open List Nat


/--
attribute generated:
- [path](?lemma=List.ProdDrop.eq.MulProdDrop_Add_1.of.GtLength)
- [comm](?lemma=List.MulProdDrop_Add_1.eq.ProdDrop.of.GtLength)
-/
@[path, comm]
private lemma main
  [One α] [CommMagma α]
  {s : List α}
-- given
  (h : s.length > i) :
-- imply
  (s.drop i).prod = (s.drop (i + 1)).prod * s[i] := by
-- proof
  simpa [mul_comm] using ProdDrop.eq.Mul_ProdDrop_Add_1.of.GtLength h


-- created on 2025-10-23
-- updated on 2026-12-04
