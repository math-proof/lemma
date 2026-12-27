import Lemma.Nat.EqIndexGet.of.Lt.InjOnRange
open Nat


@[path]
private lemma main
  {n j : ℕ}
  {x : ℕ → ℤ}
-- given
  (h : (Finset.range n).image x = Finset.Ico 0 (n : ℤ))
  (h_j : j < n) :
-- imply
  IndexOf.index (x j) x n = j := by
-- proof
  apply EqIndexGet.of.Lt.InjOnRange x n _ h_j
  exact Finset.card_image_iff.mp (by rw [h, Int.card_Ico, Finset.card_range]; omega)


-- created on 2020-10-25
