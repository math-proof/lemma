module
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexBalancedTransferBridge.Part2
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexHorizontalTransitionWitness
    {T : EvenTorus} (vertical : Fin T.height → SixVertexRow T.width)
    (j : Fin T.height) :=
  {horizontal : SixVertexRow T.width //
    svHorizontalIce T.width_pos
      (vertical (SixVertexArrows.cyclicPred T.height_pos j))
      (vertical j) horizontal}

end StatMech.FrontierD
