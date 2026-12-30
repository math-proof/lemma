module
public import Def.Combinatorics.Enumerative.FaultFree3xnTiling.Part11
@[expose] public section


namespace MetaMathlibExt

abbrev ff3ColumnFilling (a b : Finset (Fin 3)) :=
  {v : Option (Fin 2) //
    Disjoint a b ∧
      Disjoint a (ff3VerticalRows v) ∧ Disjoint b (ff3VerticalRows v)}

end MetaMathlibExt
