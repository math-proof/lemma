module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.CauchyBinet

/-- The constant x matrix (all entries equal to x). -/
def constMatrix {R : Type*} [CommRing R] {n : ℕ} (x : R) : Matrix (Fin n) (Fin n) R :=
  fun _ _ => x

end AlgebraicCombinatorics.CauchyBinet
