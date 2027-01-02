module
public import Mathlib.Combinatorics.Graph.Basic
@[expose] public section


namespace StatMech.Ising

abbrev kwg_SubdivVertex (V E : Type*) := Sum V (E × Bool)

end StatMech.Ising
