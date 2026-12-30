import Lemma.List.ProdTailSet.eq.Mul_ProdTail.LtLength_0.Gt_0
import Lemma.Nat.AddMul.lt.Mul.of.Lt.Lt
import Lemma.Nat.Lt.of.Lt.Le
import Lemma.Nat.Le.of.Eq
import Lemma.List.Prod.eq.Mul_ProdTail.of.GtLength_0
open List Nat


@[path]
private lemma main
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (h_d : d.val > 0)
  (h_i : i < s[0])
  (h_t : t < n * s.tail.prod) :
-- imply
  i * (s.set d (n * s[d])).tail.prod + t < (s.take d).prod * (n * (s.drop d).prod) := by
-- proof
  rw [Fin.getElem_fin, ProdTailSet.eq.Mul_ProdTail.LtLength_0.Gt_0 h_d]
  apply Lt.of.Lt.Le (AddMul.lt.Mul.of.Lt.Lt h_i h_t)
  apply Le.of.Eq
  repeat rw [mul_comm (a := n)]
  repeat rw [Mul_Mul.eq.MulMul]
  apply Mul.of.Eq
  rw [MulProdS.eq.ProdAppend]
  simp
  rw [Prod.eq.Mul_ProdTail.of.GtLength_0 (s := s)]


-- created on 2025-07-17
-- updated on 2026-12-04
