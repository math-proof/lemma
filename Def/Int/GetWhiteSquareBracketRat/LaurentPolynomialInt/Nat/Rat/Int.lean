module
public import Mathlib
@[expose] public section
open scoped Nat PowerSeries


/-- Evaluation of a Laurent polynomial coefficient with a shift parameter.
For c ∈ LaurentPolynomial ℤ and shift e, evaluate at z = v·X^b with base exponent a·e.
This sends T^ℓ → v^ℓ·X^{(a·e + b·ℓ).toNat}, computing the combined exponent correctly. -/
noncomputable def Int.evalLaurentCoeffShifted (a b : ℤ) (v : ℚ) (e : ℕ) (c : LaurentPolynomial ℤ) : ℚ⟦X⟧ :=
  letI : TopologicalSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := ⟨rfl⟩
  letI := PowerSeries.WithPiTopology.instTopologicalSpace (R := ℚ)
  c.coeff.support.sum fun ℓ => ((c.coeff ℓ : ℚ) * v^ℓ) • PowerSeries.X ^ (a * e + b * ℓ).toNat
