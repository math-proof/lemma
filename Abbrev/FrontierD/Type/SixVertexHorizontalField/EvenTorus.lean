module
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexHorizontalCompletionBigrade
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexVerticalCompletion
    (T : EvenTorus) (horizontal : SixVertexHorizontalField T) :=
  {vertical : T.Vertex -> Bool //
    (sixVertexArrowsOfFields horizontal vertical).IceRule}

end StatMech.FrontierD
