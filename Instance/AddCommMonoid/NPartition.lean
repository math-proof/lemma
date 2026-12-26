module
public import Theorem.Combinatorics.Enumerative.Partition.NPartition.Part4
@[expose] public section


namespace NPartition

section

variable {N : ℕ}
variable {N : ℕ}

/-- `NPartition N` forms an `AddCommMonoid` under component-wise addition.
    This enables using generic Mathlib lemmas about `AddCommMonoid` with `NPartition`. -/
instance : AddCommMonoid (NPartition N) where
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  nsmul := nsmulRec

end

end NPartition
