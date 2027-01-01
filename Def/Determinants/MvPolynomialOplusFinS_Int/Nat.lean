module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- The x-factor for an ordered pair: X_{inl i} - X_{inl j}. -/
noncomputable def xFactor' (m : ℕ) (p : Σ _ : Fin m, Fin m) : 
    MvPolynomial (Fin m ⊕ Fin m) ℤ :=
  MvPolynomial.X (Sum.inl p.1) - MvPolynomial.X (Sum.inl p.2)

/-- The y-factor for an ordered pair: X_{inr i} - X_{inr j}. -/
noncomputable def yFactor' (m : ℕ) (p : Σ _ : Fin m, Fin m) : 
    MvPolynomial (Fin m ⊕ Fin m) ℤ :=
  MvPolynomial.X (Sum.inr p.1) - MvPolynomial.X (Sum.inr p.2)

end AlgebraicCombinatorics.Determinants
