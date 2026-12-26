module
public import Structure.Combinatorics.Enumerative.Partition.NPartition
@[expose] public section


namespace NPartition

section

variable {N : ℕ}
variable {N : ℕ}

/-- Coercion to a function. -/
instance : CoeFun (NPartition N) (fun _ => Fin N → ℕ) := ⟨parts⟩

end

end NPartition
