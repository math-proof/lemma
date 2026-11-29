module

public import Mathlib
public import Initialize.Tactic.Attr.Basic

public section


@[path, comm, mp, mpr]
private theorem main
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
