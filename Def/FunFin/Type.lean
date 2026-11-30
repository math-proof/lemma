module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-- The function view of `List.Vector.head`: the first entry of `v : Fin (n + 1) → α`. -/
def Function.head {n : ℕ} {α : Type*} (v : Fin (n + 1) → α) : α :=
  v ⟨0, Nat.succ_pos n⟩
