module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- The evaluated polynomial Cauchy matrix entry at x_i = i, y_j = m + j -/
def evalPolyCauchyEntry (m : ℕ) (i j : Fin m) : ℤ :=
  ∏ k ∈ Finset.univ.filter (· ≠ j), ((i : ℤ) + m + k)

end AlgebraicCombinatorics.Determinants
