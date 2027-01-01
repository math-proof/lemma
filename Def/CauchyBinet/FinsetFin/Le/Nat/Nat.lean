module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.CauchyBinet

/-- The finset {0, 1, ..., k-1} ⊆ Fin n. -/
def prefixFinset (n k : ℕ) (_hk : k ≤ n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val < k)

end AlgebraicCombinatorics.CauchyBinet
