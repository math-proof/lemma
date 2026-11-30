module
public import Initialize.Tactic.Attr.Basic
public import Theorem.List.ProdAppend.eq.MulProdS
public import Lemma.List.Take.eq.AppendTake.of.GtLength
open List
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
  rw [Take.eq.AppendTake.of.GtLength h]
  rw [ProdAppend.eq.MulProdS]
  simp


-- created on 2025-10-27
-- updated on 2026-11-29
