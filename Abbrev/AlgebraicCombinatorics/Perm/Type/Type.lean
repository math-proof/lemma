module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics

/-- The transposition swapping `i` and `j`. In Mathlib, this is `Equiv.swap i j`.
    (def.perm.tij)

    A transposition `t_{i,j}` is the permutation of `X` that:
    - sends `i` to `j` (see `transposition_apply_left`)
    - sends `j` to `i` (see `transposition_apply_right`)
    - leaves all other elements unchanged (see `transposition_apply_of_ne_of_ne`) -/
abbrev transposition {X : Type*} [DecidableEq X] (i j : X) : Equiv.Perm X := Equiv.swap i j

end AlgebraicCombinatorics
