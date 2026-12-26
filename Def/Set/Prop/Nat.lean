module
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Order.Filter.Cofinite
@[expose] public section
open Filter
open scoped Pointwise


namespace Set

/-- `A` is an asymptotic additive basis of order `n` if every sufficiently large
element is a sum of `n` elements of `A`. -/
def IsAsymptoticAddBasisOfOrder {M : Type*} [AddCommMonoid M] (A : Set M) (n : ℕ) : Prop :=
  ∀ᶠ a in cofinite, a ∈ n • A

/-- `A` is an exact additive basis of order `n` if every element is a sum of
`n` elements of `A`. -/
def IsAddBasisOfOrder {M : Type*} [AddCommMonoid M] (A : Set M) (n : ℕ) : Prop := ∀ a, a ∈ n • A

/-- `A` is a weak additive basis of order `n` if every element is a sum of at
most `n` elements of `A`. -/
def IsWeakAddBasisOfOrder {M : Type*} [AddCommMonoid M] (A : Set M) (n : ℕ) : Prop := ∀ a, ∃ m ≤ n, a ∈ m • A

end Set
