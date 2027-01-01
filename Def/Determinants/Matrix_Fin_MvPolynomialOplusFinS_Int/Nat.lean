module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- The polynomial Cauchy matrix over MvPolynomial (Fin n ⊕ Fin n) ℤ.
    Entry (i, j) is ∏_{k ≠ j} (X_{inl i} + X_{inr k}). -/
noncomputable def polyCauchyMat' (m : ℕ) : 
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin m ⊕ Fin m) ℤ) :=
  Matrix.of fun i j => ∏ k ∈ Finset.univ.filter (· ≠ j), 
    (MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr k))

end AlgebraicCombinatorics.Determinants
