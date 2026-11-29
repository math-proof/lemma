module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
  {x : α} :
-- imply
  ⌈-x⌉ = -⌊x⌋ := by
-- proof
  apply Int.ceil_neg


-- created on 2025-11-07
-- updated on 2026-11-29
