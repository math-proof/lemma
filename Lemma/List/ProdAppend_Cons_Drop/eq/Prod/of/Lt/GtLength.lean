module
public import Initialize.Tactic.Attr.Basic
public import Theorem.List.ProdAppend.eq.MulProdS
public import Lemma.Nat.MulMul
public import Lemma.List.ProdTake_Add_1.eq.MulProdTake.of.GtLength
public import Theorem.List.ProdDrop.eq.Mul_ProdDrop_Add_1.of.GtLength
public import Lemma.List.ProdTake.eq.MulProdS.of.Ge
open List Nat
public section


@[path]
private lemma main
  [CommMonoid α]
  {s : List α}
  {i j : ℕ}
-- given
  (h_j : s.length > j)
  (h_i : i < j) :
-- imply
  (s.take i ++ s[j] :: s.slice (i + 1) j ++ s[i] :: s.drop (j + 1)).prod = s.prod := by
-- proof
  repeat rw [ProdAppend.eq.MulProdS]
  repeat rw [ProdCons.eq.Mul_Prod]
  rw [← mul_assoc]
  rw [MulMul.comm (c := s[i])]
  rw [← ProdTake_Add_1.eq.MulProdTake.of.GtLength (by linarith)]
  rw [← mul_assoc]
  rw [MulMul.comm (b := s[j])]
  rw [mul_assoc]
  rw [Mul_ProdDrop_Add_1.eq.ProdDrop.of.GtLength (by assumption)]
  rw [← ProdTake.eq.MulProdS.of.Ge (by assumption)]
  simp


-- created on 2025-06-14
-- updated on 2026-11-29
