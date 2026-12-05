module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-- The function view of `List.Vector.tail`: drop the first entry, so the entry at `i` is
`v (i + 1)`. The empty vector has empty tail. -/
def Function.tail {n : ℕ} {α : Type*} (v : Fin n → α) : Fin (n - 1) → α :=
  match n with
  | 0 => fun i => i.elim0
  | _ + 1 => fun i => v i.succ
