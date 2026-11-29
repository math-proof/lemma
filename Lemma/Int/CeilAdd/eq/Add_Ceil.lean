module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.Add
public import Theorem.Int.CeilAdd.eq.AddCeil
open Nat Int
public section


@[path]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
  {x : α}
  {d : ℤ} :
-- imply
  ⌈d + x⌉ = d + ⌈x⌉ := by
-- proof
  rw [Add.comm]
  rw [CeilAdd.eq.AddCeil]
  rw [Add.comm]


-- created on 2025-03-15
-- updated on 2026-11-29
