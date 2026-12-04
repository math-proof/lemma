import Lemma.List.ProdTailSet.eq.MulProdTail.LtLength_0.Gt_0
open List Nat


@[path]
private lemma main
  [CommMonoid α]
  {s : List α}
-- given
  (h_d : d > 0)
  (h_s : s.length > d)
  (n : α) :
-- imply
  (s.set d (n * s[d])).tail.prod = n * s.tail.prod := by
-- proof
  repeat rw [mul_comm (a := n)]
  apply ProdTailSet.eq.MulProdTail.LtLength_0.Gt_0 h_d h_s n


-- created on 2025-07-12
-- updated on 2026-12-04
