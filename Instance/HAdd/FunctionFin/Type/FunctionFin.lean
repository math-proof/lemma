module
public import Mathlib.Data.Nat.Init
@[expose] public section


/-- `a + c` adds the scalar `c` to every entry of `a : Fin n → α`. -/
instance instHAddFinFun {n : ℕ} {α : Type u} [Add α] : HAdd (Fin n → α) α (Fin n → α) where
  hAdd a c := fun i => a i + c
