module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Vector.Basic

@[expose] public section

/-- Drop `i` elements from a vector of length `n`; we can have `i > n`. -/
def Function.drop (i : ℕ) {n : ℕ} (v : Fin n → α) : Fin (n - i) → α :=
  (List.Vector.drop i (List.Vector.ofFn v)).get

/-- Take `i` elements from a vector of length `n`; we can have `i > n`. -/
def Function.take (i : ℕ) {n : ℕ} (v : Fin n → α) : Fin (min i n) → α :=
  (List.Vector.take i (List.Vector.ofFn v)).get
