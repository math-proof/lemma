module
public import Instance.LE.NPartition
@[expose] public section


namespace NPartition

section

variable {N : ℕ}
variable {N : ℕ}

instance instPreorder : Preorder (NPartition N) where
  le := (· ≤ ·)
  le_refl := fun μ i => le_refl (μ.parts i)
  le_trans := fun μ ν ρ hab hbc i => le_trans (hab i) (hbc i)

end

end NPartition
