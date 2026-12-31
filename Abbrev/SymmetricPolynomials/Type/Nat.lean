module
public import Abbrev.Combinatorics.Young.Definitions
@[expose] public section
open MvPolynomial Finset


namespace AlgebraicCombinatorics.SymmetricPolynomials

/-- The n-th elementary symmetric polynomial.
    Label: def.sf.ehp -/
noncomputable abbrev e {K : Type*} [CommRing K] {N : ℕ} (n : ℕ) : P K N := esymm (Fin N) K n

/-- The n-th complete homogeneous symmetric polynomial.
    Label: def.sf.ehp -/
noncomputable abbrev h {K : Type*} [CommRing K] {N : ℕ} [DecidableEq (Fin N)]
    (n : ℕ) : P K N := hsymm (Fin N) K n

/-- The n-th power sum symmetric polynomial.
    Label: def.sf.ehp -/
noncomputable abbrev p {K : Type*} [CommRing K] {N : ℕ} (n : ℕ) : P K N := psum (Fin N) K n

/-- A monomial represented by its exponent vector.
    In the textbook, a monomial is x₁^{a₁} x₂^{a₂} ⋯ x_N^{a_N}.
    We represent it by the exponent vector (a₁, a₂, ..., a_N) ∈ ℕ^N.
    Label: def.sf.monomial -/
abbrev Monomial (N : ℕ) := Fin N →₀ ℕ

end AlgebraicCombinatorics.SymmetricPolynomials
