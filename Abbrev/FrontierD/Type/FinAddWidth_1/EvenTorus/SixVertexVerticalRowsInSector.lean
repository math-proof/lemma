module
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexBalancedTransferBridge.Part2
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexVerticalRowsInSector
    (T : EvenTorus) (sector : Fin (T.width + 1)) :=
  {vertical : Fin T.height → SixVertexRow T.width //
    sixVertexUpCount (vertical (svFinLast T.height_pos)) = sector.val}

end StatMech.FrontierD
