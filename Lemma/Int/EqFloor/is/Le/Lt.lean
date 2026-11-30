module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Int.EqFloor.is.Le.Lt)
- [comm](?lemma=Int.EqFloor.is.Le.Lt)
- [mp](?lemma=Int.EqFloor.is.Le.Lt)
- [mpr](?lemma=Int.EqFloor.is.Le.Lt)
-/
@[path, comm, mp, mpr]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
-- given
  (a : α)
  (z : ℤ) :
-- imply
  ⌊a⌋ = z ↔ ↑z ≤ a ∧ a < ↑z + 1 :=
-- proof
  Int.floor_eq_iff


-- created on 2025-03-20
-- updated on 2026-11-29
