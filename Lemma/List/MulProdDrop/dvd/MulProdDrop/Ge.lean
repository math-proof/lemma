import Lemma.List.ProdDrop.dvd.ProdDrop.Ge
import Lemma.Nat.Mul.dvd.Mul.Dvd
open List Nat


@[path]
private lemma main
  [CommMonoid α]
-- given
  (h : i ≥ j)
  (s : List α)
  (n : α) :
-- imply
  (s.drop i).prod * n ∣ (s.drop j).prod * n:= by
-- proof
  apply Mul.dvd.Mul.Dvd
  apply ProdDrop.dvd.ProdDrop.Ge h


-- created on 2025-11-29
