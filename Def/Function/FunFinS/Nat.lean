module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-- The function view of `List.Vector.range`: the identity map on `Fin n`. -/
def Function.range (n : ℕ) : Fin n → Fin n :=
  fun i => i
