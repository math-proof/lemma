import Lemma.List.ProdDrop.dvd.ProdDrop.Ge
import Lemma.Nat.Mul.dvd.Mul.Dvd
open Nat List


@[path]
private lemma main
  [CommMonoid α]
-- given
  (h : i ≥ j)
  (s : List α)
  (n : α) :
-- imply
  n * (s.drop i).prod ∣ n * (s.drop j).prod := by
-- proof
  apply Mul.dvd.Mul.Dvd.left
  apply ProdDrop.dvd.ProdDrop.Ge h


-- created on 2025-11-29
