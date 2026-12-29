module
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexConfigurationCumulativePairedBranch
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexConfigurationCumulativePairedBranchEmbeddings
    (T : EvenTorus) (middle : Fin (T.width + 1))
    (hmiddle_pos : 0 < middle.val) (hmiddle_lt : middle.val < T.width) :=
  TwoBranchMonotoneEmbeddings
    (SixVertexConfigurationCumulativeSource T middle hmiddle_pos hmiddle_lt)
    (SixVertexConfigurationCumulativeTarget T middle)
    sixVertexConfigurationCumulativeTotalC
    sixVertexConfigurationCumulativeTotalC

end StatMech.FrontierD
