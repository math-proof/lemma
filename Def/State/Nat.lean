module
public import Def.Combinatorics.Enumerative.Partition.PentagonalJacobi.Part5
@[expose] public section
open AlgebraicCombinatorics


/-- The "partition size" of a state: the n such that energy(S) = |parnum(S)|² + 2n.

This is well-defined by energy_eq_parnum_sq_add_even and equals the size of the
unique partition μ with excitedState (parnum S) μ = S. -/
noncomputable def AlgebraicCombinatorics.State.partitionSize (S : State) : ℕ :=
  (S.energy - S.parnum.natAbs ^ 2) / 2
