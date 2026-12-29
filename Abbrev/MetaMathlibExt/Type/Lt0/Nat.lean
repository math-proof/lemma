module
public import Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part31
@[expose] public section


namespace MetaMathlibExt

abbrev ZagAnchoredOrder (n : ℕ) (hn : 0 < n) :=
  {e : Equiv.Perm (Fin n) //
    e (zagBasePoint ⟨0, hn⟩) = zagBasePoint ⟨0, hn⟩}

end MetaMathlibExt
