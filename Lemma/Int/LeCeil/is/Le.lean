module
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Int.LeCeil.is.Le)
- [comm](?lemma=Int.LeCeil.is.Le)
- [mp](?lemma=Int.LeCeil.is.Le)
- [mpr](?lemma=Int.LeCeil.is.Le)
-/
@[path, comm, mp, mpr]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
-- given
  (x : α)
  (n : ℤ) :
-- imply
  ⌈x⌉ ≤ n ↔ x ≤ n :=
-- proof
  Int.ceil_le


-- created on 2025-05-05
