module
public import Mathlib
@[expose] public section
open Matrix BigOperators Finset


namespace AlgebraicCombinatorics.Determinants

/-- The set of ordered pairs (i, j) with i < j in Fin m.
    Used to index the linear factors in the Cauchy determinant formula. -/
def orderedPairs' (m : ℕ) : Finset (Σ _ : Fin m, Fin m) :=
  Finset.univ.sigma (fun i : Fin m => Ioi i)

end AlgebraicCombinatorics.Determinants
