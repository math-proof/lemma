module
public import Def.GroupTheory.Perm.Basics.Part2
@[expose] public section


namespace AlgebraicCombinatorics.SymmetricPolynomials

/-- Simple transposition s_k swaps positions k and k+1.
    
    This is an alias for the canonical definition `AlgebraicCombinatorics.simpleTransposition`
    from `Permutations/Basics.lean`. The canonical definition uses `Fin (N - 1)` to encode
    the constraint that k + 1 < N.
    
    Label: lem.sf.simples-enough -/
abbrev simpleTransposition {N : ℕ} (k : Fin (N - 1)) : Equiv.Perm (Fin N) :=
  AlgebraicCombinatorics.simpleTransposition k

end AlgebraicCombinatorics.SymmetricPolynomials
