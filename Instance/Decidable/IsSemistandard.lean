module
public import Instance.Combinatorics.Young.LittlewoodRichardson.Part2
@[expose] public section


namespace AlgebraicCombinatorics

section

variable {R : Type*} [CommRing R]
variable {N : ℕ}

/-- IsSemistandard is decidable since it's a conjunction of foralls over finite types. -/
noncomputable instance isSemistandard_decidable {lam mu : Fin N → ℕ} (T : Tableau lam mu) :
    Decidable (IsSemistandard T) := by
  unfold IsSemistandard
  infer_instance

end

end AlgebraicCombinatorics
