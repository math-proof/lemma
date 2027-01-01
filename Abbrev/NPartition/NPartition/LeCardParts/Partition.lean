module
public import Def.Combinatorics.Enumerative.Partition.NPartition.Part7
public import Abbrev.SymmetricFunctions.Type.Nat
@[expose] public section


namespace AlgebraicCombinatorics.SymmetricFunctions.NPartition

/-- Convert a partition (as a `Nat.Partition`) to an N-partition by padding with zeros.
    Re-export of `_root_.NPartition.ofPartition`. -/
abbrev ofPartition {N : ℕ} {n : ℕ} (p : Nat.Partition n) (hp : Multiset.card p.parts ≤ N) : NPartition N :=
  _root_.NPartition.ofPartition p hp

end AlgebraicCombinatorics.SymmetricFunctions.NPartition
