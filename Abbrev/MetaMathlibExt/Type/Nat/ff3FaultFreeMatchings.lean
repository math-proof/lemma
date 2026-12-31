module
public import Def.Combinatorics.Enumerative.FaultFree3xnTiling.Part2
@[expose] public section


namespace MetaMathlibExt

abbrev ff3FaultFreeMatchings (n : ℕ) :=
  {D : Finset (Finset (TilingCell n)) //
    ff3IsMatching D ∧ IsVerticalFaultFree D}

end MetaMathlibExt
