module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-- The function view of `List.Vector.replicate`: the constant map. -/
def Function.replicate (n : ℕ) (a : α) : Fin n → α :=
  fun _ => a
