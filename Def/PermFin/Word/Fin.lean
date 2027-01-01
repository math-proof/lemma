module
public import Theorem.GroupTheory.Perm.Inversions2.Part3
@[expose] public section


namespace Equiv.Perm

/-- The block a_i for row i: [s_{i'-1}, s_{i'-2}, ..., s_i] where i' = i + ℓ_i(σ).
This is a descending sequence of simple transpositions.
If ℓ_i(σ) = 0, this is the empty list.

The product of this block is the cycle (i', i'-1, ..., i) which moves element
at position i to position i'. -/
def lehmerBlock {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Word n :=
  (List.finRange (lehmerEntry σ i)).map fun k =>
    ⟨i.val + lehmerEntry σ i - 1 - k.val, lehmerBlock_idx_bound σ i k.val k.isLt⟩

end Equiv.Perm
