module
public import Class.Transpose
public import Mathlib.Data.Nat.Init
@[expose] public section


/-- Turn a row `Fin n → α` into the column matrix whose single column is that row. -/
instance instTransposeFunFin {n : ℕ} {α : Type*} :
    Transpose (Fin n → α) (Fin n → Fin 1 → α) where
  transpose v := fun i _ => v i
