module
public import Def.Combinatorics.Enumerative.W4PathDominoTilings.Part2
@[expose] public section


namespace MetaMathlibExt

instance horizFintype (U : Finset (Fin 4)) : Fintype (HorizPairing U) :=
  Subtype.fintype _

end MetaMathlibExt
