import Lemma.List.ProdSet.eq.MulProd_Mul_ProdDrop_Add_1.GtLength
import Lemma.Nat.Dvd_Mul
open List Nat


@[path]
private lemma main
  [CommMonoid α]
  {s : List α}
-- given
  (h : s.length > i)
  (a : α) :
-- imply
  a ∣ (s.set i a).prod := by
-- proof
  rw [ProdSet.eq.MulProd_Mul_ProdDrop_Add_1.GtLength h]
  apply Dvd_Mul.Dvd
  apply Dvd_Mul.left


-- created on 2025-07-12
