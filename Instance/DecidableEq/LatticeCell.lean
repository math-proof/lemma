module
public import Def.Combinatorics.Enumerative.LunnonDimensionDecomposition
@[expose] public section


namespace MetaMathlibExt

instance latticeCellDecEq_aux (d : ℕ) : DecidableEq (latticeCell d) :=
  inferInstanceAs (DecidableEq (Fin d → ℤ))

end MetaMathlibExt
