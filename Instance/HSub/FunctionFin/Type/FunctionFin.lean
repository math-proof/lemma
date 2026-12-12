module
public import Mathlib.Data.Nat.Init
@[expose] public section


/-- `a - c` subtracts the scalar `c` from every entry of `a : Fin n → α`. -/
instance instHSubFinFun {n : ℕ} {α : Type u} [Sub α] : HSub (Fin n → α) α (Fin n → α) where
  hSub a c := fun i => a i - c
