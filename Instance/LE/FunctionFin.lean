module
public import Mathlib.Data.Nat.Init
@[expose] public section


/-- `a ≤ b` compares every entry of `a b : Fin n → α` pointwise. -/
instance instLEFinFun {n : ℕ} {α : Type u} [LE α] : LE (Fin n → α) where
  le a b := ∀ i, a i ≤ b i
