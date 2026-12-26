module
public import Def.Combinatorics.Enumerative.IntegerCompositions.Part4
@[expose] public section


namespace AlgebraicCombinatorics.Composition

/--
The set of all compositions of `n` into `k` parts is finite.
-/
instance fintypeOfSizeIntoParts (n k : ℕ) : Fintype (ofSizeIntoParts n k) :=
  Fintype.ofEquiv _ (equivMathlibFiltered n k).symm

end AlgebraicCombinatorics.Composition
