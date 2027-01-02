module
public import Def.StatisticalMechanics.Code.FrontierD.SixVertex
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexConfiguration (T : EvenTorus) :=
  {ω : SixVertexArrows T // ω.IceRule}

end StatMech.FrontierD
