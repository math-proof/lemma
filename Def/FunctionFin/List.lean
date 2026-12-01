module

public import Mathlib.Data.List.Basic

@[expose] public section

/-- The function view of `List.Vector.val`: the entries of `v : Fin n → α` as a list. -/
def Function.val {n : ℕ} {α : Type*} (v : Fin n → α) : List α := List.ofFn v
