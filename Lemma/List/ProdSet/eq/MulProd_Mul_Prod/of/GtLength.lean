module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.Set.eq.AppendTake__Cons_Drop.of.GtLength
public import Theorem.List.ProdAppend.eq.MulProdS
public import Lemma.List.ProdCons.eq.Mul_Prod
public import Theorem.Nat.Mul.of.Eq
public import Theorem.Nat.MulMul.eq.Mul_Mul
open List Nat
public section


@[path, comm]
private lemma main
  [Monoid α]
  {s : List α}
-- given
  (h : s.length > i)
  (a : α) :
-- imply
  (s.set i a).prod = (s.take i).prod * (a * (s.drop (i + 1)).prod) := by
-- proof
  rw [Set.eq.AppendTake__Cons_Drop.of.GtLength h]
  rw [ProdAppend.eq.MulProdS]
  apply Mul.of.Eq.left
  rw [ProdCons.eq.Mul_Prod]


-- created on 2025-07-12
-- updated on 2026-11-29
