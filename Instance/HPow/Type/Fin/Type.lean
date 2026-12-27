module
public import Mathlib.Data.Nat.Notation
@[expose] public section


/-- Use the natural value of a finite index as an exponent. -/
instance instHPowFinExponent {α : Type u} {n : ℕ} [HPow α ℕ α] :
    HPow α (Fin n) α where
  hPow x i := x ^ (i : ℕ)
