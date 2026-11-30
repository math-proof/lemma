module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-- The function view of `List.Vector.tail`: drop the first entry, so the entry at `i` is
`v (i + 1)`. -/
def Function.tail {n : ℕ} {α : Type*} (v : Fin (n + 1) → α) : Fin n → α :=
  fun i => v i.succ
