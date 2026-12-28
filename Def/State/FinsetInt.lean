module
public import Theorem.Combinatorics.Enumerative.Partition.PentagonalJacobi.Part5
@[expose] public section
open AlgebraicCombinatorics


/-- The excited levels as a finset. -/
noncomputable def AlgebraicCombinatorics.State.excitedLevelsFinset (S : State) : Finset ℤ :=
  (State.excitedLevelsSet_finite S).toFinset
