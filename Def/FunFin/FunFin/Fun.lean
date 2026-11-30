module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-- Elementwise application of a unary function to a finitely indexed function, the function view
of `List.Vector.map`. The function comes after the vector so that `v.map f` reads the same as on
`List.Vector`. -/
def Function.map (v : Fin n → α) (f : α → β) : Fin n → β :=
  fun i => f (v i)
