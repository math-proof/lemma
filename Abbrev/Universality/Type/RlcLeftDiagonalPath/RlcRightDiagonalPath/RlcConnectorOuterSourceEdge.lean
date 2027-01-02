module
public import Def.StatisticalMechanics.Code.Universality.RSWConnectorFiniteGraph.Part60
@[expose] public section


namespace StatMech.Universality

abbrev RlcConnectorOuterSourceEdge {n : Int}
    (gamma : RlcRightDiagonalPath n) (gamma' : RlcLeftDiagonalPath n) :=
  {e : (rlc_connectorFiniteGraph gamma gamma').edgeSet //
    e ∉ Set.range (rlc_connectorInnerSourceEdge gamma gamma')}

end StatMech.Universality
