module
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
@[expose] public section


namespace Matrix

/-- Nat-indexed row of a `Fin m`-row matrix: `A[i]'h` is row `i` for `i < m`. -/
instance instGetElemMatrixFinNat {m : ℕ} {β : Type*} {α : Type*} :
    GetElem (Matrix (Fin m) β α) ℕ (β → α) (fun _ i => i < m) where
  getElem A i h := A ⟨i, h⟩

end Matrix
