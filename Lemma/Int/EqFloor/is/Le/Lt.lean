module
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Int.EqFloor.is.Le.Lt)
- [comm](?lemma=Int.Le.is.EqFloor.Lt)
- [mp](?lemma=Int.Le.EqFloor.Lt)
- [mpr](?lemma=Int.EqFloor.Le.Lt)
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

-- Preserve the names exported before `@[mp]` / `@[mpr]` dropped `.of.`.
alias Int.Le.Lt.of.EqFloor := Int.Le.EqFloor.Lt
alias Int.EqFloor.of.Le.Lt := Int.EqFloor.Le.Lt


-- created on 2025-03-20
-- updated on 2026-12-30
