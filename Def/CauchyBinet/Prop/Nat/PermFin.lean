module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.CauchyBinet

/-- A permutation "preserves [k]" if it maps elements with index < k to elements with index < k. -/
def preservesPrefix {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∀ i : Fin n, i.val < k ↔ (σ i).val < k

end AlgebraicCombinatorics.CauchyBinet
