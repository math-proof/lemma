module
public import Mathlib.Data.Nat.Init
@[expose] public section


/-- `a ^ b` raises every entry of `a : Fin n → α` to the matching entry of `b : Fin n → β`. -/
instance instHPowFinFun {n : ℕ} {α : Type u} {β : Type v} [HPow α β α] :
    HPow (Fin n → α) (Fin n → β) (Fin n → α) where
  hPow a b := fun i => a i ^ b i
