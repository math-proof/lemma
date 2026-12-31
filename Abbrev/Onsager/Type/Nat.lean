module
public import Def.StatisticalMechanics.Code.Walls.kwd_crosscountparity
public import Instance.DecidableRel.AdjOns_rectDualGraph
@[expose] public section


namespace StatMech.Onsager

open StatMech.Ising StatMech.Lattice StatMech.FrontierA StatMech.Walls in
abbrev ons_PlusRectEvenSubgraph (n : Nat) :=
  {F : Finset (Sym2
      (ons_RectDualVertex (2 * n + 1) (2 * n + 1))) //
    F ∈ evenSubgraphs
      (ons_rectDualGraph (2 * n + 1) (2 * n + 1))}

end StatMech.Onsager
