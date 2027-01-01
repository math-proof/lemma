module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- The numerator: ∏_{i<j} (i - j)² -/
def evalNumerator (m : ℕ) : ℤ :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((i : ℤ) - j) * ((i : ℤ) - j)

end AlgebraicCombinatorics.Determinants
