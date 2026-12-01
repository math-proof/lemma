module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-- The function view of `List.Vector.headD`: the first entry, or `d` when `n = 0`. -/
def Function.headD {n : ℕ} {α : Type*} (v : Fin n → α) (d : α) : α :=
  if h : 0 < n then v ⟨0, h⟩ else d
