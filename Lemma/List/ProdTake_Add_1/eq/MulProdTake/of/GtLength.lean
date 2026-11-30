module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.DropTake.eq.ListGet.of.GtLength
public import Lemma.List.ProdTake.eq.Mul_ProdDropTake.of.Ge
public import Theorem.Nat.Mul.of.Eq
open List Nat
public section


@[path]
private lemma main
  [Monoid α]
  {s : List α}
-- given
  (h : s.length > i) :
-- imply
  (s.take (i + 1)).prod = (s.take i).prod * s[i] := by
-- proof
  rw [ProdTake.eq.Mul_ProdDropTake.of.Ge (j := i) (by omega)]
  apply Mul.of.Eq.left
  rw [DropTake.eq.ListGet.of.GtLength h]
  simp


-- created on 2025-06-14
-- updated on 2026-11-29
