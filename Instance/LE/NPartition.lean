module
public import Structure.Combinatorics.Enumerative.Partition.NPartition
@[expose] public section


namespace NPartition

section

variable {N : ℕ}
variable {N : ℕ}

/-- Containment of partitions: μ ≤ ν means μᵢ ≤ νᵢ for all i -/
instance instLE : LE (NPartition N) where
  le μ ν := ∀ i, μ.parts i ≤ ν.parts i

end

end NPartition
