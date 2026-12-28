module
public import Mathlib
@[expose] public section


/-- The backward map: (block indices, partial elements) → blocky subset -/
def Nat.componentsToSubset (d n : ℕ) (B P : Finset ℕ) : Finset ℕ :=
  let completeBlocks := B.biUnion (fun i => (Finset.range d).image (fun j => i * d + j))
  let partialElems := P.image (fun p => (n / d) * d + p)
  completeBlocks ∪ partialElems
