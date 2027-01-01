module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- Substitution that sets x_i = x_j (replaces X_{inl i} with X_{inl j}). -/
noncomputable def substX_inl (m : ℕ) (i j : Fin m) : 
    MvPolynomial (Fin m ⊕ Fin m) ℤ →ₐ[ℤ] MvPolynomial (Fin m ⊕ Fin m) ℤ :=
  MvPolynomial.aeval (fun k => 
    if k = Sum.inl i then MvPolynomial.X (Sum.inl j) else MvPolynomial.X k)

/-- Substitution that sets y_i = y_j (replaces X_{inr i} with X_{inr j}). -/
noncomputable def substY_inr (m : ℕ) (i j : Fin m) : 
    MvPolynomial (Fin m ⊕ Fin m) ℤ →ₐ[ℤ] MvPolynomial (Fin m ⊕ Fin m) ℤ :=
  MvPolynomial.aeval (fun k => 
    if k = Sum.inr i then MvPolynomial.X (Sum.inr j) else MvPolynomial.X k)

end AlgebraicCombinatorics.Determinants
