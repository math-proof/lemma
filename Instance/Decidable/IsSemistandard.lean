module
public import Instance.Fintype.Brace
public import Theorem.Combinatorics.Young.LittlewoodRichardson
@[expose] public section


namespace AlgebraicCombinatorics

section

variable {R : Type*} [CommRing R]
variable {N : ℕ}

/-- IsSemistandard is decidable since it's a conjunction of foralls over finite types. -/
noncomputable instance isSemistandard_decidable {lam mu : Fin N → ℕ} (T : Tableau lam mu) :
    Decidable (IsSemistandard T) := by
  unfold IsSemistandard
  letI : Fintype {c : Fin N × ℕ // c ∈ skewYoungDiagram lam mu} :=
    (skewYoungDiagram_finite lam mu).fintype
  infer_instance

end

end AlgebraicCombinatorics
