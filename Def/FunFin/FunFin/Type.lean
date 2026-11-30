module

public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-- Prepend an element to a function on `Fin n`, the function view of `List.Vector.cons`. The
element type of the result is constant, so the family argument of `Fin.cons` is pinned here. -/
def Function.cons (a : α) {n : ℕ} (v : Fin n → α) : Fin (n + 1) → α :=
  Fin.cons a v

/-- `Function.cons a v` at `0` is `a`, the function view of `List.Vector.get` at the head. -/
@[simp] theorem Function.cons_zero (a : α) {n : ℕ} (v : Fin n → α) :
    Function.cons a v (0 : Fin (n + 1)) = a :=
  rfl

/-- The function view of `List.Vector.push`: append `a`, giving a function on `Fin (n + 1)`. -/
def Function.push {n : ℕ} {α : Type*} (v : Fin n → α) (a : α) : Fin (n + 1) → α :=
  fun i => if h : (i : ℕ) < n then v ⟨i, h⟩ else a
