import Lemma.Nat.Dvd_Mul
import Lemma.List.ProdTail.eq.MulProdS.Gt_0
open List Nat


@[path]
private lemma main
  [CommMonoid α]
  {d : ℕ}
-- given
  (h : d > 0)
  (s : List α) :
-- imply
  (s.drop d).prod ∣ s.tail.prod := by
-- proof
  rw [ProdTail.eq.MulProdS.Gt_0 h]
  apply Dvd_Mul


-- created on 2025-07-08
-- updated on 2026-12-31
