module

public import Mathlib.Data.Vector.Basic

@[expose] public section

/-- Drop `i` elements from a vector of length `n`; we can have `i > n`. -/
def Function.drop (i : ℕ) {n : ℕ} (v : Fin n → α) : Fin (n - i) → α :=
  (List.Vector.drop i (List.Vector.ofFn v)).get
