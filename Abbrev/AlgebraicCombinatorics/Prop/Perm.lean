module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics

/-- A permutation is a cycle if any two non-fixed points are related by repeated
    application of the permutation. -/
abbrev IsCycle {X : Type*} (σ : Equiv.Perm X) : Prop := Equiv.Perm.IsCycle σ

end AlgebraicCombinatorics
