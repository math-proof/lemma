module
public import Def.GroupTheory.Perm.Basics.Part4
@[expose] public section


namespace AlgebraicCombinatorics

/-- Decidable instance for IsInvolution on finite types. -/
instance instDecidableIsInvolution {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) : Decidable (IsInvolution σ) :=
  inferInstanceAs (Decidable (σ * σ = 1))

end AlgebraicCombinatorics
