module
public import Def.Combinatorics.Enumerative.IntegerCompositions.Part12
@[expose] public section


namespace AlgebraicCombinatorics.BoundedWeakComposition

/--
The set of bounded weak compositions is finite.
-/
instance fintype (n k p : ℕ) : Fintype (BoundedWeakComposition n k p) := 
  Fintype.subtype (Finset.univ.filter (fun α => (∑ i, (α i).val) = n)) (by simp)

end AlgebraicCombinatorics.BoundedWeakComposition
