module
public import Abbrev.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairLoopFiber
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexLoopDecoratedPair
    (T : EvenTorus) (left right : Fin (T.width + 1)) :=
  Sigma fun pair : SixVertexMarkedSectorConfiguration T left ×
      SixVertexMarkedSectorConfiguration T right =>
    SixVertexCompatibleLoopPairing pair.1.1 ×
      SixVertexCompatibleLoopPairing pair.2.1

end StatMech.FrontierD
