import Lemma.List.ProdDropEraseIdx.eq.MulProdSDrop.Ge
import Lemma.Nat.Dvd_Mul
open List Nat


@[path]
private lemma main
  [CommMonoid α]
-- given
  (h : i ≥ j)
  (s : List α) :
-- imply
  (s.drop (i + 1)).prod ∣ ((s.eraseIdx i).drop j).prod := by
-- proof
  rw [ProdDropEraseIdx.eq.MulProdSDrop.Ge h]
  apply Dvd_Mul


-- created on 2025-11-21
