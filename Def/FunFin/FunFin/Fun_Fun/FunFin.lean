module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-- Elementwise application of a binary function to finitely indexed functions.
The function type comes after the first argument so that `a.map₂ f b` reads the same as
on `List.Vector`; with `f` first, dot notation would unify `a : Fin n → α` with `α → β → γ`. -/
def Function.map₂ (a : Fin n → α) (f : α → β → γ) (b : Fin n → β) : Fin n → γ :=
  fun i => f (a i) (b i)
