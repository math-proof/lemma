module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.CauchyBinet

/-- The matrix with x on all entries except diagonal which has x + dᵢ.
    (Used in Proposition prop.det.x+ai) -/
def constPlusDiagMatrix {R : Type*} [CommRing R] {n : ℕ} (x : R) (d : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => x + if i = j then d i else 0

end AlgebraicCombinatorics.CauchyBinet
