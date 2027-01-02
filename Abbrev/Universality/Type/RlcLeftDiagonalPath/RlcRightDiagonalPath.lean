module
public import Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part51
@[expose] public section


namespace StatMech.Universality

abbrev RlcConnectorInnerVertex {n : Int}
    (gamma : RlcRightDiagonalPath n) (gamma' : RlcLeftDiagonalPath n) :=
  {x : RlcConnectorVertex n // RlcConnectorInnerCore gamma gamma' x}

abbrev RlcConnectorCollaredOuterVertex {n : Int}
    (gamma : RlcRightDiagonalPath n) (gamma' : RlcLeftDiagonalPath n) :=
  RlcConnectorVertex n ⊕
    ((Ising.kwg_Edge
      (rlc_connectorAugmentedPlanarDomain gamma gamma') × Bool) ⊕
      Ising.kwg_Face (rlc_connectorCollaredPlanarDomain gamma gamma'))

end StatMech.Universality
