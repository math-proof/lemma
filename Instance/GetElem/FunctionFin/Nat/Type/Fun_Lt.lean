module
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
@[expose] public section


/-- `f[i]` with `i : ℕ` on `f : Fin n → α` is `f ⟨i, i < n⟩`. -/
instance instGetElemFinNat {n : ℕ} {α : Type*} : GetElem (Fin n → α) ℕ α (fun _ i => i < n) where
  getElem f i h := f ⟨i, h⟩
