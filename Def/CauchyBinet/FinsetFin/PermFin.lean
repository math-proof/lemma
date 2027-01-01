module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.CauchyBinet

/-- The set of fixed points of a permutation. -/
def fixedPoints' {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => σ i = i)

end AlgebraicCombinatorics.CauchyBinet
