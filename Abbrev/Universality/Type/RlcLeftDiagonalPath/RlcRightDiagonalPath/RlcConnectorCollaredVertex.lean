module
public import Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part38
@[expose] public section


namespace StatMech.Universality

open StatMech.Percolation StatMech.Lattice StatMech.RSW.Box in
abbrev RlcConnectorCollaredVertex {n : Int}
    (gamma : RlcRightDiagonalPath n) (gamma' : RlcLeftDiagonalPath n) :=
  {x : Site 2 // x ∈ rlc_connectorCollaredSites gamma gamma'}

end StatMech.Universality
