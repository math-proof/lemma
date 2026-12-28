module
public import Instance.Decidable.IsSplitBlock
@[expose] public section
open AlgebraicCombinatorics.SignedCounting


/-- The set of split block indices for a subset S -/
def Nat.splitBlockIndices (d n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (n / d)).filter (fun i => isSplitBlock d n i S)
