module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Int.CeilAdd.eq.Add_Ceil
public import Lemma.Int.CeilNeg.eq.NegFloor
public import Theorem.Int.Sub.eq.Add_Neg
open Int
public section


@[path]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
-- given
  (d : ℤ)
  (x : α) :
-- imply
  ⌈d - x⌉ = d - ⌊x⌋ := by
-- proof
  rw [Sub.eq.Add_Neg]
  rw [CeilAdd.eq.Add_Ceil]
  rw [CeilNeg.eq.NegFloor]
  rw [Add_Neg.eq.Sub]


-- created on 2025-11-07
-- updated on 2026-11-29
