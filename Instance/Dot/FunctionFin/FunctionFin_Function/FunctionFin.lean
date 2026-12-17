module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Init
public import Notation.Infixr.Dot
@[expose] public section

open scoped BigOperators

/-- Vector times matrix-shaped function: `(v ⬝ M) j = ∑ i, v i * M i j`. -/
instance instDotFunctionFinFunctionFinFunction {m n : ℕ} {α : Type*}
    [Mul α] [AddCommMonoid α] :
    Dot (Fin m → α) (Fin m → Fin n → α) (Fin n → α) where
  dot v M j := ∑ i, v i * M i j
