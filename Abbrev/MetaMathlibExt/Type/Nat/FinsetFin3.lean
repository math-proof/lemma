module
public import Def.Combinatorics.Enumerative.FaultFree3xnTiling.Part13
@[expose] public section


namespace MetaMathlibExt

abbrev ff3Code (a : Finset (Fin 3)) (n : ℕ) : Type :=
  Σ p : Fin n → ff3Profile,
    ∀ j : Fin (n + 1), ff3ColumnFilling (ff3Incoming a p j) (ff3Outgoing p j)

end MetaMathlibExt
