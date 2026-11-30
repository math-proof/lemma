module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.ProdTake.eq.Mul_ProdDropTake.of.Ge
public import Lemma.List.Slice.eq.DropTake
open List
public section


@[path]
private lemma main
  [Monoid α]
-- given
  (h : i ≥ j)
  (s : List α) :
-- imply
  (s.take i).prod = (s.take j).prod * (s.slice j i).prod := by
-- proof
  rw [ProdTake.eq.Mul_ProdDropTake.of.Ge h]
  rw [Slice.eq.DropTake]


-- created on 2025-06-14
-- updated on 2026-11-29
