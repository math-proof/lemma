module
public import Mathlib
@[expose] public section


/-- A blocky subset of `[n]` (when `n` is even) is a union of blocks `{0,1}, {2,3}, ...`.
Each block is either fully included or fully excluded. -/
def Nat.IsBlocky (n : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.range n ∧
  ∀ i : ℕ, 2 * i + 1 < n → ((2 * i ∈ S) ↔ (2 * i + 1 ∈ S))
