import Lemma.List.TakeDrop.eq.Cons_TakeDrop.of.GtLength
open List Nat


/--
attribute generated:
- [path](?lemma=List.ProdTake_Add_1.eq.MulProdTakeDrop_Add_1_Get.GtLength)
- [comm](?lemma=List.MulProdTakeDrop.eq.ProdTakeDrop.of.GtLength)
-/
@[path, comm]
private lemma main
  [One α] [CommMagma α]
  {s : List α}
-- given
  (h : s.length > i) :
-- imply
  ((s.drop i).take (d + 1)).prod = ((s.drop (i + 1)).take d).prod * s[i] := by
-- proof
  simp [TakeDrop.eq.Cons_TakeDrop.of.GtLength h, mul_comm]


-- created on 2025-10-24
-- updated on 2026-12-04
