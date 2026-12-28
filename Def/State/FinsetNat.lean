module
public import Structure.Combinatorics.Enumerative.Partition.PentagonalJacobi
@[expose] public section


namespace AlgebraicCombinatorics.State

/-- Extract the P component (nonnegative levels) from a state.
For a state S, this returns {n ∈ ℕ : n ∈ S.levels}. -/
noncomputable def toP (S : State) : Finset ℕ :=
  S.finite_nonneg.toFinset.image (fun p => p.toNat)

/-- Extract the N component (missing negative levels) from a state.
For a state S, this returns {n ∈ ℕ : -(n+1) ∉ S.levels}. -/
noncomputable def toN (S : State) : Finset ℕ :=
  S.finite_negative_missing.toFinset.image (fun p => (-p - 1).toNat)

end AlgebraicCombinatorics.State
