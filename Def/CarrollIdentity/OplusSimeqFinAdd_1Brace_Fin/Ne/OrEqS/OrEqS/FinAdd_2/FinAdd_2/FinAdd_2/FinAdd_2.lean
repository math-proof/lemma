module
public import Theorem.LinearAlgebra.Matrix.CarrollIdentity
@[expose] public section


namespace MetaMathlibExt.CarrollIdentity

noncomputable def carrollSplitEquiv {m : ℕ} {S : Type*} [CommRing S] (i j : Fin (m + 2))
    (p q : Fin (m + 2)) (hp : p = i ∨ p = j)
    (hq : q = i ∨ q = j) (hqp : q ≠ p) : Fin (m + 1) ≃ {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} ⊕ Fin 1 :=
  Equiv.ofBijective _ (carrollSplit_bijective i j p q hp hq hqp)

end MetaMathlibExt.CarrollIdentity
