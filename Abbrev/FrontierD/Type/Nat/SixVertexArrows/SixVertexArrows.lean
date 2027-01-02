module
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairCTypeHall.Part4
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairExplicitDecoration
public import Abbrev.FrontierD.Type.SixVertexArrows.SixVertexArrows
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexExplicitMarkedPairDecoration
    {T : EvenTorus} (omega eta : SixVertexArrows T) (k : Nat) :=
  MarkedBinaryDecoration (SixVertexPairCTypeSite omega eta) k

end StatMech.FrontierD
