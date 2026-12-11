module
public import Mathlib.Data.Nat.Init
@[expose] public section


/-- `a < b` compares every entry of `a b : Fin n → α` pointwise. -/
instance instLTFinFun {n : ℕ} {α : Type u} [LT α] : LT (Fin n → α) where
  lt a b := ∀ i, a i < b i
