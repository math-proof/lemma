module
public import Def.Combinatorics.Young.LittlewoodRichardson.Part12
@[expose] public section


namespace AlgebraicCombinatorics

section

variable {R : Type*} [CommRing R]
variable {N : ℕ}

/-- Decidability of isMisstep. -/
instance isMisstep_decidable (α : Fin N → ℕ) (k : Fin N) : Decidable (isMisstep α k) := by
  unfold isMisstep
  infer_instance

end

end AlgebraicCombinatorics
