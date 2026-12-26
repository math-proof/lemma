module
public import Theorem.Combinatorics.Enumerative.Partition.NPartition
@[expose] public section


namespace NPartition

section

variable {N : ℕ}
variable {N : ℕ}

/-- Decidable equality for N-partitions. -/
instance instDecidableEq : DecidableEq (NPartition N) := fun μ ν =>
  decidable_of_iff (μ.parts = ν.parts) parts_ext_iff.symm

end

end NPartition
