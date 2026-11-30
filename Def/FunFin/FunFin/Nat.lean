module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-- The first `m` entries of a function on `Fin (m + n)`, the function view of
`List.Vector.take`. -/
def Function.take (m : ℕ) {n : ℕ} (v : Fin (m + n) → α) : Fin m → α :=
  fun i => v (Fin.castAdd n i)

/-- The last `n` entries of a function on `Fin (m + n)`, the function view of
`List.Vector.drop`. -/
def Function.drop (m : ℕ) {n : ℕ} (v : Fin (m + n) → α) : Fin n → α :=
  fun j => v (Fin.natAdd m j)
