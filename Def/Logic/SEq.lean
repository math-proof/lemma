module

public import Mathlib.Tactic

@[expose] public section

/--
heterogeneous/asymptotic equality
-/
def SEq {α : Sort u} {Vector : α → Sort v} {n m : α} (a : Vector n) (b : Vector m) : Prop :=
  n = m ∧ HEq a b

/--
Heterogeneous equality of `Fin`-indexed functions: the indices agree and the functions are
heterogeneous. This is `SEq` with the family fixed to `fun k => Fin k → α`, which unification
cannot infer from the operands alone.
-/
def Function.SEq {α : Type*} {n m : ℕ} (a : Fin n → α) (b : Fin m → α) : Prop :=
  n = m ∧ HEq a b

/-- Recover the index type, the family and the index of a vector-like type, so that `a ≃ b` can
infer `SEq`'s family when the operands are plain functions (`Fin n → α`): there the family
`fun k => Fin k → α` is not inferable by unification, but it is recoverable from the type. -/
class SEq.Family (β : Sort u) where
  ι : Type*
  fam : ι → Sort u
  idx : ι

instance (α : Type u) (n : ℕ) : SEq.Family (Fin n → α) where
  ι := ℕ
  fam := fun k => Fin k → α
  idx := n

instance (α : Type u) (n : ℕ) : SEq.Family (List.Vector α n) where
  ι := ℕ
  fam := fun k => List.Vector α k
  idx := n

