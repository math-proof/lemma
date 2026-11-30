module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Int.CeilAdd.eq.AddCeil)
- [comm](?lemma=Int.CeilAdd.eq.AddCeil)
-/
@[path, comm]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
-- given
  (x : α)
  (d : ℤ) :
-- imply
  ⌈x + d⌉ = ⌈x⌉ + d :=
-- proof
  Int.ceil_add_intCast x d


-- created on 2025-03-04
-- updated on 2026-11-29
