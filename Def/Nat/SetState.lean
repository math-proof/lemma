module
public import Def.Combinatorics.Enumerative.Partition.PentagonalJacobi.Part5
@[expose] public section
open AlgebraicCombinatorics


/-- The set of states with a given energy is finite. -/
def Nat.statesWithEnergy (d : ℕ) : Set State := {S : State | S.energy = d}
