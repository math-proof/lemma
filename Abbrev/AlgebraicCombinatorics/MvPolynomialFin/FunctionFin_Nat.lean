module
public import Def.Combinatorics.Young.MonomialSymmetric
@[expose] public section


namespace AlgebraicCombinatorics


/-- x^α = ∏ᵢ xᵢ^(αᵢ) for an N-tuple α.

    This is an alias for `AlgebraicCombinatorics.SymmetricFunctions.monomialExp` from MonomialSymmetric.lean.
    The two definitions are identical: both equal `∏ i, X i ^ α i`.

    See also: `xPow_eq_monomialExp` for the equivalence lemma. -/
noncomputable abbrev xPow {R : Type*} [CommRing R] {N : ℕ} (α : Fin N → ℕ) : MvPolynomial (Fin N) R :=
  AlgebraicCombinatorics.SymmetricFunctions.monomialExp α

end AlgebraicCombinatorics
