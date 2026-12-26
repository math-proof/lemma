module
public import Theorem.Combinatorics.Enumerative.Partition.NPartition.Part7
@[expose] public section


namespace NPartition

section

variable {N : ℕ}
variable {N : ℕ}

/-- Decidability of membership in Young diagram -/
instance youngDiagram_decidableMem (μ : NPartition N) :
    DecidablePred (· ∈ μ.youngDiagram) := fun c =>
  decidable_of_iff (c.2 < μ.parts c.1) mem_youngDiagram.symm

end

end NPartition
