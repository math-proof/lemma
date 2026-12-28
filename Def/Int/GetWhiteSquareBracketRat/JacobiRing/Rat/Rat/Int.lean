module
public import Abbrev.AlgebraicCombinatorics.Type
public import Def.Int.GetWhiteSquareBracketRat.LaurentPolynomialInt.Rat
public import Def.Int.GetWhiteSquareBracketRat.LaurentPolynomialInt.Nat.Rat.Int
@[expose] public section
open scoped Nat PowerSeries
open AlgebraicCombinatorics


/-- Full evaluation map from JacobiRing to ℚ⟦X⟧.
Sends a power series f = ∑_e c_e · q^e (where c_e ∈ LaurentPolynomial ℤ)
to ∑_e evalLaurentCoeff(c_e) · u^e · X^{ae}.

This is well-defined when:
- a > 0 (ensures exponents ae are nonnegative for e ≥ 0)
- a ≥ |b| (ensures exponents ae + bℓ are nonnegative for all ℓ in supports)
-/
noncomputable def Int.evalJacobi (a b : ℤ) (u v : ℚ) (f : JacobiRing) : ℚ⟦X⟧ :=
  letI : TopologicalSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := ⟨rfl⟩
  letI := PowerSeries.WithPiTopology.instTopologicalSpace (R := ℚ)
  -- For each coefficient c_e of q^e in f, evaluate c_e at z = v·X^b,
  -- then multiply by u^e and shift by X^{ae}
  ∑' e : ℕ, (u^e : ℚ) • Int.evalLaurentCoeff b v (PowerSeries.coeff e f) * PowerSeries.X ^ (a * e).toNat

/-- Corrected full evaluation map from JacobiRing to ℚ⟦X⟧.
This version computes the combined exponent (a·e + b·ℓ).toNat correctly,
avoiding the truncation issue in the original evalJacobi. -/
noncomputable def Int.evalJacobiCorrect (a b : ℤ) (u v : ℚ) (f : JacobiRing) : ℚ⟦X⟧ :=
  letI : TopologicalSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := ⟨rfl⟩
  letI := PowerSeries.WithPiTopology.instTopologicalSpace (R := ℚ)
  ∑' e : ℕ, (u^e : ℚ) • Int.evalLaurentCoeffShifted a b v e (PowerSeries.coeff e f)
