module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- Substitution that replaces X_i with X_j in a multivariate polynomial. -/
noncomputable def substXiToXj {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]
    (i j : σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval (fun k => if k = i then MvPolynomial.X j else MvPolynomial.X k)

end AlgebraicCombinatorics.Determinants
