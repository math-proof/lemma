module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.LengthInsertIdx.eq.Add_Length_1.of.GeLength
public import Def.Data.List.List.Basic
public import Theorem.Nat.Add
open List Nat
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length ≥ i)
  (a : α) :
-- imply
  (s.insertIdx i a).length = 1 + s.length := by
-- proof
  rw [LengthInsertIdx.eq.Add_Length_1.of.GeLength h]
  rw [Nat.Add.Comm]


-- created on 2025-06-08
-- updated on 2026-11-29
