module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar

/-!
# Pointwise scalar division on `Fin n → α`

`a / c` for `a : Fin n → α` and `c : α` divides every entry by `c`, the function view of
`Instance.Data.Vector.Basic.Arithmetic`'s `HDiv (Vector α n) α`.
-/

@[expose] public section

/-- `a / c` divides every entry of `a : Fin n → α` by the scalar `c`. -/
instance instHDivFinFun {n : ℕ} {α : Type u} [Div α] : HDiv (Fin n → α) α (Fin n → α) where
  hDiv a c := fun i => a i / c
