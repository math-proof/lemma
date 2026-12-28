module
public import Def.Combinatorics.Enumerative.LunnonDimensionDecomposition
@[expose] public section


namespace MetaMathlibExt

instance subsingleton_cell_zero_aux : Subsingleton (latticeCell 0) := by
  constructor
  intro x y
  funext k
  exact Fin.elim0 k

end MetaMathlibExt
