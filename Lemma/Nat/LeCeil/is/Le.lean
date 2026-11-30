module
public import Lemma.Int.LeCeil.is.Le
public section

open Int


@[path, comm, mp, mpr]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
-- given
  (x : α)
  (n : ℕ) :
-- imply
  ⌈x⌉ ≤ n ↔ x ≤ n := by
-- proof
  simp [LeCeil.is.Le]


-- created on 2025-11-08
