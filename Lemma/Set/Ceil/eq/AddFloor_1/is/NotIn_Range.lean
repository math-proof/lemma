import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.Ceil.eq.AddFloor_1.is.NotIn_Range)
- [comm](?lemma=Set.Ceil.eq.AddFloor_1.is.NotIn_Range)
- [mp](?lemma=Set.Ceil.eq.AddFloor_1.is.NotIn_Range)
- [mpr](?lemma=Set.Ceil.eq.AddFloor_1.is.NotIn_Range)
-/
@[path, comm, mp, mpr]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]
-- given
  (x : α) :
-- imply
  ⌈x⌉ = ⌊x⌋ + 1 ↔ x ∉ Set.range Int.cast :=
-- proof
  Int.ceil_eq_floor_add_one_iff_notMem x


-- created on 2025-07-31
