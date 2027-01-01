module
public import Def.Combinatorics.Enumerative.Partition.NPartition.Part7
public import Abbrev.SymmetricFunctions.Type.Nat
@[expose] public section


namespace AlgebraicCombinatorics.SymmetricFunctions.NPartition

/-- Convert an N-partition to a partition by removing trailing zeros.
    Re-export of `_root_.NPartition.toPartition`. -/
abbrev toPartition {N : ℕ} (mu : NPartition N) : Nat.Partition mu.size :=
  _root_.NPartition.toPartition mu

end AlgebraicCombinatorics.SymmetricFunctions.NPartition
