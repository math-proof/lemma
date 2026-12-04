import Lemma.Nat.MulMul.eq.Mul_Mul
import Lemma.Nat.MulMul
import Theorem.List.ProdAppend.eq.MulProdS
import Lemma.List.EqAppendTake__Drop
open List Nat


@[path]
private lemma main
  [CommMonoid α]
-- given
  (s : List α)
  (n : α)
  (d : ℕ):
-- imply
  (s.take d).prod * (n * (s.drop d).prod) = n * s.prod := by
-- proof
  rw [Mul_Mul.eq.MulMul]
  rw [MulMul.comm]
  rw [MulProdS.eq.ProdAppend]
  rw [EqAppendTake__Drop]
  rw [mul_comm]


-- created on 2025-07-17
-- updated on 2026-12-04
