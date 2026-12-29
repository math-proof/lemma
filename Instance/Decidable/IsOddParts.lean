module
public import Def.Combinatorics.Enumerative.Partition.Basics.Part5
@[expose] public section


namespace Nat.Partition

instance {n : ℕ} (p : Partition n) : Decidable (IsOddParts p) :=
  inferInstanceAs (Decidable (∀ i ∈ p.parts, Odd i))

end Nat.Partition
