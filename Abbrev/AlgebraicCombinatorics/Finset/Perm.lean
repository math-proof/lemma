module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics

/-- The support of a cycle (the set of elements it moves). -/
abbrev cycleSupport {X : Type*} [DecidableEq X] [Fintype X] (σ : Equiv.Perm X) : Finset X :=
  σ.support

end AlgebraicCombinatorics
