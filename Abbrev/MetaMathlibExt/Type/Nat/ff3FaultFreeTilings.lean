module
public import Def.Combinatorics.Enumerative.FaultFree3xnTiling.Part2
@[expose] public section


namespace MetaMathlibExt

abbrev ff3FaultFreeTilings (n : ℕ) :=
  {T : Finset (Finset (TilingCell n)) //
    IsSquareDominoTiling T ∧ IsVerticalFaultFree T}

end MetaMathlibExt
