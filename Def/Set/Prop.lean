module
public import Def.Set.Prop.Nat
@[expose] public section


namespace Set

/-- `A` is an asymptotic additive basis (of some finite order). -/
def IsAsymptoticAddBasis {M : Type*} [AddCommMonoid M] (A : Set M) : Prop := ∃ n, A.IsAsymptoticAddBasisOfOrder n

/-- A weak additive basis of some order. -/
def IsWeakAddBasis {M : Type*} [AddCommMonoid M] (A : Set M) : Prop := ∃ n, A.IsWeakAddBasisOfOrder n

end Set

/-- A set in an additive commutative monoid is Sidon when every equality of
two pairwise sums is trivial up to swapping the summands. Repeated summands
are included. -/
def Set.IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)
