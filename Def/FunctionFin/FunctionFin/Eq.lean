module

public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-- The function view of `List.Vector.cast`: transport `v` along an equality `n = n'`. -/
def Function.cast {n n' : ℕ} {α : Type*} (v : Fin n → α) (h : n = n') : Fin n' → α :=
  fun i => v (Fin.cast h.symm i)
