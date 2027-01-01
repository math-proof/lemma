module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section


namespace MetaMathlibExt.CarrollIdentity

def carrollBwd {m : ℕ} (i j : Fin (m + 2)) :
    Fin (m + 2) → {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} ⊕ Fin 2 :=
  fun k => if h : k ≠ i ∧ k ≠ j then Sum.inl ⟨k, h⟩
    else Sum.inr (if k = i then 0 else 1)

end MetaMathlibExt.CarrollIdentity
