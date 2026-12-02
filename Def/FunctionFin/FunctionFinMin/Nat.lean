module

public import Mathlib.Data.Vector.Basic

@[expose] public section

/-- Take `i` elements from a vector of length `n`; we can have `i > n`. -/
def Function.take (i : ℕ) {n : ℕ} (v : Fin n → α) : Fin (min i n) → α :=
  (List.Vector.take i (List.Vector.ofFn v)).get
