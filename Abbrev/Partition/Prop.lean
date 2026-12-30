module
public import Mathlib
@[expose] public section


namespace Nat.Partition

/-- A partition containing 1 as a part. -/
abbrev containsOne {n : ℕ} (p : Partition n) : Prop := 1 ∈ p.parts

end Nat.Partition
