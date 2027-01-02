module
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairExplicitDecoration.Part5
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexExplicitMarkedResolution
    {T : EvenTorus} {omega eta : SixVertexArrows T} {k : Nat}
    (decoration : SixVertexExplicitMarkedPairDecoration omega eta k) :=
  ({x : Bool × T.Vertex //
      x ∈ sixVertexExplicitUnresolvedSiteFinset decoration} -> Bool)

end StatMech.FrontierD
