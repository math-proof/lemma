module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- Generalized denominator: ∏_{i,j : Fin n}(i + offset + j) -/
def genDenom (n offset : ℕ) : ℚ :=
  ∏ i : Fin n, ∏ j : Fin n, ((i : ℚ) + offset + j)

end AlgebraicCombinatorics.Determinants


namespace AlgebraicCombinatorics.Determinants

/-- The numerator over ℚ -/
def evalNumeratorQ (m : ℕ) : ℚ :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((i : ℚ) - j) * ((i : ℚ) - j)

/-- The denominator over ℚ -/
def evalDenominatorQ (m : ℕ) : ℚ :=
  ∏ i : Fin m, ∏ j : Fin m, ((i : ℚ) + m + j)

/-- Helper to compute the LHS of the Desnanot-Jacobi Cauchy identity -/
def desnanot_jacobi_cauchy_lhs (m : ℕ) : ℚ :=
  evalNumeratorQ (m + 8) / genDenom (m + 8) (m + 8)

/-- Helper to compute the RHS of the Desnanot-Jacobi Cauchy identity -/
def desnanot_jacobi_cauchy_rhs (m : ℕ) : ℚ :=
  let N₆ := evalNumeratorQ (m + 6)
  let N₇ := evalNumeratorQ (m + 7)
  let D_inner := genDenom (m + 6) (m + 10)
  let D₀₀ := genDenom (m + 7) (m + 10)
  let D_LL := genDenom (m + 7) (m + 8)
  let D₀L := genDenom (m + 7) (m + 9)
  (N₇^2 / (D₀₀ * D_LL) - N₇^2 / D₀L^2) * D_inner / N₆

end AlgebraicCombinatorics.Determinants
