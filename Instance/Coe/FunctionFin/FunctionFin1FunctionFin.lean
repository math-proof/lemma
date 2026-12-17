module
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
@[expose] public section


/-- Coerce a vector `v : Fin n → α` to the singleton row matrix-shaped function
`fun _ i => v i : Fin 1 → Fin n → α`. -/
instance instCoeFinFunRow {n : ℕ} {α : Type*} :
  Coe (Fin n → α) (Fin 1 → Fin n → α) where
  coe v := fun _ i => v i
