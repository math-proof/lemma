module
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairLoopFiber.Part3
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairCTypeHall.Part4
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairExplicitDecoration.Part3
public import Abbrev.FrontierD.Type.Nat.SixVertexArrows.SixVertexArrows
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexResolvedLoopMarkedPair
    (T : EvenTorus) (left right : Fin (T.width + 1)) (k : Nat) :=
  Sigma fun decorated : SixVertexLoopDecoratedPair T left right =>
    Fin ((sixVertexLoopDecoratedPairTotalC decorated).choose k)

abbrev SixVertexExplicitMarkedDecoratedPair
    (T : EvenTorus) (left right : Fin (T.width + 1)) (k : Nat) :=
  Sigma fun pair : SixVertexMarkedSectorConfiguration T left ×
      SixVertexMarkedSectorConfiguration T right =>
    SixVertexExplicitMarkedPairDecoration pair.1.1 pair.2.1 k

end StatMech.FrontierD
