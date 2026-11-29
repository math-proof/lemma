import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.GeFloor.is.Ge)
- [comm](?lemma=Int.GeFloor.is.Ge)
- [mp](?lemma=Int.GeFloor.is.Ge)
- [mpr](?lemma=Int.GeFloor.is.Ge)
-/
@[path, comm, mp, mpr]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
-- given
  (x : α)
  (n : ℤ) :
-- imply
  ⌊x⌋ ≥ n ↔ x ≥ n :=
-- proof
  Int.le_floor


-- created on 2025-05-05
