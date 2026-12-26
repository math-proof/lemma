module
public import Abbrev.Combinatorics.Young.Definitions
@[expose] public section


namespace AlgebraicCombinatorics.SymmetricPolynomials

section

variable {K : Type*} [CommRing K]
variable {N : ℕ}
variable {σ : Type*}

/-- The polynomial ring P K N is a commutative K-algebra.
    Label: def.sf.PS -/
noncomputable instance P_isCommRing' : CommRing (P K N) := inferInstance

end

end AlgebraicCombinatorics.SymmetricPolynomials
