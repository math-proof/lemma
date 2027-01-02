module
public import Abbrev.FrontierD.Type.LtVal_Width.Lt0Val.FinAddWidth_1.EvenTorus
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexConfigurationPhysicalCommonFactor.Part3
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexBalancedTransferBridge.Part10
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairCTypeHall.Part4
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexConfigurationPhysicalRowCycle.Part6
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexPhysicalRowCycleTarget
    (T : EvenTorus) (middle : Fin (T.width + 1)) :=
  SixVertexMarkedSectorRowCycle T middle ×
    SixVertexMarkedSectorRowCycle T middle

end StatMech.FrontierD


namespace StatMech.FrontierD

abbrev SixVertexPhysicalRowCycleOffDiagonalTarget
    (T : EvenTorus) (middle : Fin (T.width + 1)) :=
  {target : SixVertexPhysicalRowCycleTarget T middle //
    target.1 ≠ target.2}

end StatMech.FrontierD
