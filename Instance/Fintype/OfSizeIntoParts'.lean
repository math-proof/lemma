module
public import Def.Combinatorics.Enumerative.IntegerCompositions.Part9
@[expose] public section


namespace AlgebraicCombinatorics.WeakComposition.ofSizeIntoParts'

/-- Fintype instance via the equivalence with `Sym`. -/
instance fintype (n k : ℕ) : Fintype (ofSizeIntoParts' n k) :=
  Fintype.ofEquiv _ (equivSym n k).symm

end AlgebraicCombinatorics.WeakComposition.ofSizeIntoParts'
