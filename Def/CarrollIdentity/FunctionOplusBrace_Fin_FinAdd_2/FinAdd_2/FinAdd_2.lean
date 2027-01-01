module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section


namespace MetaMathlibExt.CarrollIdentity

def carrollFwd {m : ℕ} (i j : Fin (m + 2)) :
    {k : Fin (m + 2) // k ≠ i ∧ k ≠ j} ⊕ Fin 2 → Fin (m + 2) :=
  Sum.elim Subtype.val ![i, j]

end MetaMathlibExt.CarrollIdentity
