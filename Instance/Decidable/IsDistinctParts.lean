module
public import Def.Combinatorics.Enumerative.Partition.Basics.Part5
@[expose] public section


namespace Nat.Partition

instance {n : ℕ} (p : Partition n) : Decidable (IsDistinctParts p) :=
  inferInstanceAs (Decidable p.parts.Nodup)

end Nat.Partition
