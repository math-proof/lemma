module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-- The function view of `List.Vector.length`: a function on `Fin n` has length `n`. -/
def Function.length {n : ℕ} {α : Type*} (_ : Fin n → α) : ℕ := n
