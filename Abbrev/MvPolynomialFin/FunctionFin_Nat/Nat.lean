module
public import Def.Combinatorics.Young.LittlewoodRichardson.Part7
@[expose] public section


/-- The alternant a_α for an N-tuple α.
    Definition \ref{def.sf.alternants}(b) in the source.

    This is an abbreviation for `AlgebraicCombinatorics.alternant` from LittlewoodRichardson.lean,
    which defines it as ∑_{σ ∈ S_N} sign(σ) · x^(σ·α). This equals the determinant-based
    definition det(x_j^{α_i}) by `AlgebraicCombinatorics.alternant_eq_det`.

    The explicit `N` parameter is kept for backward compatibility with existing code. -/
noncomputable abbrev alternant {R : Type*} [CommRing R] (N : ℕ) (α : Fin N → ℕ) : MvPolynomial (Fin N) R :=
  AlgebraicCombinatorics.alternant α
