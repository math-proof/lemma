module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.LengthCons.eq.AddLength_1
public import Theorem.Nat.Add
open List Nat
public section


@[path]
private lemma main
-- given
  (a : α)
  (l : List α) :
-- imply
  (a :: l).length = 1 + l.length := by
-- proof
  have := LengthCons.eq.AddLength_1 a l
  rwa [Nat.Add.Comm] at this


-- created on 2025-05-08
-- updated on 2026-11-29
