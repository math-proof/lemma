module
public import Theorem.Combinatorics.Enumerative.Partition.NPartition
public import Instance.Preorder.NPartition
@[expose] public section


namespace NPartition

section

variable {N : ℕ}
variable {N : ℕ}

instance instPartialOrder : PartialOrder (NPartition N) where
  le_antisymm := fun _ _ hab hba => ext (funext fun i => le_antisymm (hab i) (hba i))

end

end NPartition
