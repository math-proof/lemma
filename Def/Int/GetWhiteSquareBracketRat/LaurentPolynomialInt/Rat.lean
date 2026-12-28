module
public import Mathlib
@[expose] public section
open scoped Nat PowerSeries


/-- Evaluation of a Laurent polynomial coefficient at z = v·X^b.
For c ∈ LaurentPolynomial ℤ, evaluate at z = v·X^b to get an element of ℚ⟦X⟧.
This sends T^ℓ → v^ℓ·X^{bℓ} when bℓ ≥ 0 for all ℓ in the support of c. -/
noncomputable def Int.evalLaurentCoeff (b : ℤ) (v : ℚ) (c : LaurentPolynomial ℤ) : ℚ⟦X⟧ :=
  letI : TopologicalSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := ⟨rfl⟩
  letI := PowerSeries.WithPiTopology.instTopologicalSpace (R := ℚ)
  c.coeff.support.sum fun ℓ => ((c.coeff ℓ : ℚ) * v^ℓ) • PowerSeries.X ^ (b * ℓ).toNat
