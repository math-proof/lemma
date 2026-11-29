module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
  {x : α} :
-- imply
  ⌈x - 1⌉ = ⌈x⌉ - 1 := by
-- proof
  simp


-- created on 2025-05-04
-- updated on 2026-11-29
