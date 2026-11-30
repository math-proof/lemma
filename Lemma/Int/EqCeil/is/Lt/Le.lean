module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Int.EqCeil.is.Lt.Le)
- [comm](?lemma=Int.EqCeil.is.Lt.Le)
- [mp](?lemma=Int.EqCeil.is.Lt.Le)
- [mpr](?lemma=Int.EqCeil.is.Lt.Le)
-/
@[path, comm, mp, mpr]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
-- given
  (a : α)
  (z : ℤ) :
-- imply
  ⌈a⌉ = z ↔ ↑z - 1 < a ∧ a ≤ ↑z :=
-- proof
  Int.ceil_eq_iff


-- created on 2025-03-20
-- updated on 2026-11-29
