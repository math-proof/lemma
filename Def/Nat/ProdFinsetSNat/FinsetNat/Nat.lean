module
public import Mathlib
@[expose] public section


/-- The forward map: blocky subset → (block indices, partial elements) -/
def Nat.subsetToComponents (d n : ℕ) (S : Finset ℕ) : Finset ℕ × Finset ℕ :=
  let blockIndices := (Finset.range (n / d)).filter (fun i => ∀ j < d, i * d + j ∈ S)
  let partialElems := (Finset.range (n % d)).filter (fun j => (n / d) * d + j ∈ S)
  (blockIndices, partialElems)
