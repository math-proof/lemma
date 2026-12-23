module
public import Mathlib.Data.Nat.Notation
@[expose] public section


/-- Coerce every entry of `v : Fin n → α` to `β`, given `[Coe α β]`. -/
instance (priority := low) instCoeFinFun {n : ℕ} {α β : Type u} [Coe α β] :
  Coe (Fin n → α) (Fin n → β) where
  coe v := fun i => Coe.coe (v i)
