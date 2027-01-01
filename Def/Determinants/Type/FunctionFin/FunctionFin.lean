module
public import Mathlib
@[expose] public section
open Matrix BigOperators Finset


namespace AlgebraicCombinatorics.Determinants

/-- The numerator of the Cauchy determinant formula:
    ∏_{i<j}((xᵢ - xⱼ)(yᵢ - yⱼ)) -/
def cauchyNumerator {K : Type*} [Field K] {m : ℕ} (x y : Fin m → K) : K :=
  ∏ i : Fin m, ∏ j ∈ Ioi i, (x i - x j) * (y i - y j)

/-- The denominator of the Cauchy determinant formula:
    ∏_{i,j}(xᵢ + yⱼ) -/
def cauchyDenominator {K : Type*} [Field K] {m : ℕ} (x y : Fin m → K) : K :=
  ∏ i : Fin m, ∏ j : Fin m, (x i + y j)

end AlgebraicCombinatorics.Determinants
