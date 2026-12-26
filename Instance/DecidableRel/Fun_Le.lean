module
public import Instance.Combinatorics.Enumerative.Partition.NPartition.Part5
@[expose] public section


namespace NPartition

section

variable {N : ℕ}
variable {N : ℕ}

/-- Decidable instance for partition containment. -/
instance instDecidableLE : DecidableRel (fun (μ ν : NPartition N) => μ ≤ ν) :=
  fun _ _ => Fintype.decidableForallFintype

end

end NPartition
