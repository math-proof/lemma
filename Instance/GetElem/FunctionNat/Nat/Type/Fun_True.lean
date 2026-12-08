module
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
@[expose] public section


/-- `f[i]` with `i : ℕ` on `f : ℕ → α` is `f i`. -/
instance instGetElemNatNat {α : Type*} : GetElem (ℕ → α) ℕ α (fun _ _ => True) where
  getElem f i _ := f i
