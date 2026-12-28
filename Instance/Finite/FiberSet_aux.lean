module
public import Def.Combinatorics.Enumerative.LunnonDimensionDecomposition.Part7
@[expose] public section


namespace MetaMathlibExt

instance finite_fiber_aux (d n : ℕ) (A : Finset (Fin d)) :
    Finite (fiberSet_aux d n A) :=
  Finite.of_injective Subtype.val (fun _ _ h => Subtype.ext h)

end MetaMathlibExt
