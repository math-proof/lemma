module
public import Instance.Combinatorics.Young.LittlewoodRichardson.Part2
@[expose] public section


namespace AlgebraicCombinatorics

section

variable {R : Type*} [CommRing R]
variable {N : ℕ}

/-- The type of all tableaux of a given shape is finite.
    This follows from the fact that entries are in Fin N and the shape is finite. -/
noncomputable instance tableau_fintype (lam mu : Fin N → ℕ) :
    Fintype (Tableau lam mu) := by
  unfold Tableau
  infer_instance

end

end AlgebraicCombinatorics
