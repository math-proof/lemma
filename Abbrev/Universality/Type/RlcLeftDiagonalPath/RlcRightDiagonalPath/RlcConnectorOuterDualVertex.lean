module
public import Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part8
@[expose] public section


namespace StatMech.Universality

abbrev RlcConnectorOuterDualVertex {n : Int}
    (gamma : RlcRightDiagonalPath n) (gamma' : RlcLeftDiagonalPath n) :=
  RlcConnectorVertex n ⊕
    ((Ising.kwg_Edge
      (rlc_connectorAugmentedPlanarDomain gamma gamma') × Bool) ⊕
      Ising.kwg_Face
        (rlc_connectorAugmentedPlanarDomain gamma gamma'))

end StatMech.Universality
