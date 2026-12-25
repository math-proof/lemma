module
public import Mathlib.Order.Lattice.Nat
public import Def.Finset.Nat
@[expose] public section
open scoped Finset


/-- The minimum number of distinct distances determined by a set of `n` points in `X`.
The explicit existence witness prevents an empty candidate set, so the infimum is never
taken silently over `∅` (where `Nat.sInf_empty = 0` would apply). -/
noncomputable def Nat.minimalDistinctDistances (X : Type*) [MetricSpace X]
    (n : ℕ) (_ : ∃ points : Finset X, #points = n) : ℕ :=
  sInf {m : ℕ | ∃ points : Finset X, #points = n ∧ points.distinctDistances = m}
