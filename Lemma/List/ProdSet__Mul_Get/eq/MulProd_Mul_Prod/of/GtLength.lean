module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.ProdSet.eq.MulProd_Mul_ProdDrop_Add_1.GtLength
public import Lemma.List.ProdDrop.eq.Mul_ProdDrop_Add_1.of.GtLength
open List Nat
public section


@[path, comm]
private lemma main
  [Monoid α]
  {s : List α}
-- given
  (h : s.length > i)
  (n : α) :
-- imply
  (s.set i (n * s[i])).prod = (s.take i).prod * (n * (s.drop i).prod) := by
-- proof
  rw [ProdSet.eq.MulProd_Mul_ProdDrop_Add_1.GtLength h]
  apply Mul.of.Eq.left
  rw [MulMul.eq.Mul_Mul]
  apply Mul.of.Eq.left
  apply Mul_ProdDrop_Add_1.eq.ProdDrop.of.GtLength


-- created on 2025-07-17
-- updated on 2026-12-31
