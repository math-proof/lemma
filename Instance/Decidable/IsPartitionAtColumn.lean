module
public import Def.Combinatorics.Young.LittlewoodRichardson.Part11
@[expose] public section


namespace AlgebraicCombinatorics

section

variable {R : Type*} [CommRing R]
variable {N : ℕ}

/-- Decidability of isPartitionAtColumn. -/
noncomputable instance isPartitionAtColumn_decidable {lam mu : Fin N → ℕ} (nu : Fin N → ℕ)
    (T : Tableau lam mu) (j : ℕ) : Decidable (isPartitionAtColumn nu T j) := by
  unfold isPartitionAtColumn IsNPartition
  infer_instance

end

end AlgebraicCombinatorics
