module
public import Def.Combinatorics.Enumerative.IntegerCompositions.Part4
@[expose] public section


namespace AlgebraicCombinatorics.Composition

/--
The set of all compositions of `n` is finite.
-/
instance fintypeOfSize (n : ℕ) : Fintype (ofSize n) :=
  Fintype.ofEquiv _ (equivMathlib n).symm

end AlgebraicCombinatorics.Composition
