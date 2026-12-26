module
public import Theorem.Combinatorics.Enumerative.Partition.NPartition.Part8
@[expose] public section


namespace NPartition

section

variable {N : ℕ}
variable {N : ℕ}

/-- Decidability of membership in skew Young diagram -/
instance skewYoungDiagram_decidableMem (lam mu : NPartition N) :
    DecidablePred (· ∈ skewYoungDiagram lam mu) := fun c =>
  decidable_of_iff (mu.parts c.1 ≤ c.2 ∧ c.2 < lam.parts c.1) mem_skewYoungDiagram.symm

end

end NPartition
